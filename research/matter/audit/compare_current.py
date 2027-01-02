"""M07 supplementary external audit, 2027-01-02. Never imports the generator.
All physics data enter after the frozen candidate CSV. Python stdlib only.
"""
import argparse
import collections
import csv
import hashlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODELS = ("FRDM2012", "WS4", "BSkG3")
MODEL_FILES = ("mass-frdm12.dat", "mass-ws4.dat", "mass-bskg3.dat")
MODEL_COUNTS = (9318, 10237, 8485)
FROZEN = "2d4306ead658e1691b6e30e83de1e880da73edcb2b8f077358d23ba387ed03d6"
NUBASE_COLUMNS = ["Z", "A", "source_line", "mass_status", "half_life_status", "other_state_records"]
MODEL_COLUMNS = ["model", "Z", "A", "mass_excess_keV", "source_line"]

def read(name, base=HERE):
    with (base / name).open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))

def write(name, columns, rows, base=HERE):
    with (base / name).open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=columns, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)

def key(row):
    return int(row["Z"]), int(row["A"])

def unique(rows):
    result = {key(r): r for r in rows}
    assert len(result) == len(rows)
    return result

def field_status(value):
    if not value.strip():
        return "blank"
    if "#" in value:
        return "estimated"
    if "*" in value:
        return "uncertain"
    return "evaluated"

def parse_nubase(raw, year):
    groups = {}
    raw = raw.read_text(encoding="utf-8")
    nrows = 0
    for line_no, line in enumerate(raw.splitlines()):
        if not line.strip() or line.startswith("#"):
            continue
        assert line[:3].isdigit() and line[4:8].isdigit(), (line_no, line)
        a, z, state = int(line[:3]), int(line[4:7]), line[7]
        rec = groups.setdefault((z, a), {"Z": z, "A": a, "other_state_records": 0})
        nrows += 1
        if state == "0":
            assert "source_line" not in rec
            rec.update(source_line=line_no, mass_status=field_status(line[18:42]),
                       half_life_status=field_status(line[69:88]))
            if year == 2020:
                rec["discovery_year"] = line[114:118].strip()
        else:
            rec["other_state_records"] += 1
    assert nrows == {2020: 5843, 2026: 6151}[year]
    out = [groups[k] for k in sorted(groups) if "source_line" in groups[k]]
    assert len(out) == {2020: 3558, 2026: 3725}[year]
    return out

def neighbor_keys(keys):
    return {(z-dz,a-da) for z,a in keys for dz,da in ((0,0),(0,1),(0,2),(1,1),(2,2))}

def parse_model(raw, name, count, needed):
    from decimal import Decimal
    out = []
    seen = set()
    for i, line in enumerate(raw.read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith("#") or not line.strip() or not line[33:43].strip():
            continue
        z,a = int(line[:4]), int(line[4:8])
        assert (z,a) not in seen
        seen.add((z,a))
        val = Decimal(line[33:43].strip()) * 1000
        assert val == int(val)
        if (z,a) in needed:
            out.append(dict(model=name,Z=z,A=a,mass_excess_keV=int(val),source_line=i))
    assert len(seen) == count
    return out

def verify_raw(raw_dir, keys):
    # Compare derived indices against original data, without touching saved files.
    for year, file in [(2020,"nubase_4.mas20.txt"),(2026,"nubase_1.mas26")]:
        expected = read(f"nubase{year}_status_index.csv")
        actual = [{k:str(v) for k,v in x.items()} for x in parse_nubase(raw_dir/file,year)]
        assert sorted(expected,key=key) == sorted(actual,key=key), year
    needed = neighbor_keys(keys)
    actual = []
    for model,file,count in zip(MODELS,MODEL_FILES,MODEL_COUNTS):
        actual.extend(parse_model(raw_dir/file,model,count,needed))
    assert read("ripl4_model_mass_subset.csv") == [{k:str(v) for k,v in x.items()} for x in actual]

def table_status(rec):
    if rec is None:
        return "absent"
    vals = rec["mass_status"], rec["half_life_status"]
    if "evaluated" in vals:
        return "nonhash_field"
    if "estimated" in vals:
        return "estimated_only"
    if vals == ("blank","blank"):
        return "empty_fields"
    return "other"

def model_screen(masses, z, a):
    """External screen only, using Mth (not Mexp). keV, atomic excess convention.
    For rounded input take the neutron and H atomic excess as 8071 and 7289 keV.
    Four positive energies exclude these four energetically open emission channels
    at the central model values, not other decays or a lack of a bound state.
    """
    me = masses.get((z,a))
    if me is None:
        return "absent", [""]*4
    es = [masses[nb]+offset-me if nb in masses else "" for nb,offset in
          (((z,a-1),8071),((z-1,a-1),7289),((z,a-2),16142),((z-2,a-2),14578))]
    if any(isinstance(v,int) and v<=0 for v in es):
        status = "nonpositive"
    elif "" in es:
        status = "incomplete"
    else:
        status = "positive_four"
    return status, es

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw-dir", type=Path, help="optionally verify compact source indices against original data")
    args = parser.parse_args()
    assert hashlib.sha256((HERE/"candidates.csv").read_bytes()).hexdigest() == FROZEN
    cs = read("candidates.csv")
    assert len(cs) == len(unique(cs)) == 3078
    if args.raw_dir:
        verify_raw(args.raw_dir, unique(cs))
    t20 = unique(read("nubase2020_status_index.csv"))
    t26 = unique(read("nubase2026_status_index.csv"))
    assert len(t20)==3558 and len(t26)==3725
    old = unique(read("externally_reviewed.csv"))
    model_rows = read("ripl4_model_mass_subset.csv")
    masses = {m: {key(r):int(r["mass_excess_keV"]) for r in model_rows if r["model"]==m} for m in MODELS}
    assert sum(map(len,masses.values()))==len(model_rows)==3101
    out = []
    for c in cs:
        z,a = key(c)
        r20,r26 = t20.get((z,a)),t26.get((z,a))
        row = dict(ID=c["ID"],Z=z,A=a,N=c["N"],source=c["source"],
                   two_empirical_anchors=int("two_empirical_anchors" in c["tags"]),
                   NUBASE2020=table_status(r20),NUBASE2026=table_status(r26),
                   n20_line=r20["source_line"] if r20 else "",
                   n26_line=r26["source_line"] if r26 else "",
                   n20_discovery_year=r20["discovery_year"] if r20 else "",
                   n26_mass_status=r26["mass_status"] if r26 else "",
                   n26_half_life_status=r26["half_life_status"] if r26 else "",
                   published_observation_verified=int(old.get((z,a),{}).get("status")=="published_observation"))
        for m in MODELS:
            status, es = model_screen(masses[m],z,a)
            row[m] = status
            for energy,val in zip(("Sn","Sp","S2n","S2p"),es):
                row[f"{m}_{energy}_keV"] = val
        out.append(row)
    write("current_comparison.csv",list(out[0]),out)
    lines = []
    def report(s):
        lines.append(s)
    groups = {"ALL":out,"HISTORICAL":[r for r in out if r["source"]!="future_intersection"],
              "EXTRAPOLATION":[r for r in out if r["source"]=="future_intersection"],
              "TWO_ANCHORS":[r for r in out if r["two_empirical_anchors"]]}
    for tag,group in groups.items():
        report(f"[{tag}] count={len(group)}")
        for t in ("NUBASE2020","NUBASE2026"):
            report(f"{t}: {dict(sorted(collections.Counter(r[t] for r in group).items()))}")
        report(f"first_listed_2026_vs_2020={sum(r['NUBASE2020']=='absent' and r['NUBASE2026']!='absent' for r in group)}")
        report(f"present_2020_and_2026={sum(r['NUBASE2020']!='absent' and r['NUBASE2026']!='absent' for r in group)}")
        missing = [r for r in group if r["NUBASE2026"]=="absent"]
        report(f"NUBASE2026_absent={len(missing)}")
        for m in MODELS:
            report(f"{m} all: {dict(sorted(collections.Counter(r[m] for r in group).items()))}")
            report(f"{m} NUBASE2026_absent: {dict(sorted(collections.Counter(r[m] for r in missing).items()))}")
        report(f"NUBASE2026_absent_with_any_model_mass={sum(any(r[m]!='absent' for m in MODELS) for r in missing)}")
        without_models = [r for r in missing if all(r[m]=="absent" for m in MODELS)]
        report(f"NUBASE2026_absent_with_no_model_mass={len(without_models)}")
        report(f"NUBASE2026_absent_with_no_model_mass_and_Z_gt_N={sum(int(r['Z'])>int(r['N']) for r in without_models)}")
        report(f"NUBASE2026_absent_and_all_models_positive_four={sum(all(r[m]=='positive_four' for m in MODELS) for r in missing)}")
        report(f"NUBASE2026_absent_and_at_least_two_models_positive_four_without_nonpositive={sum(sum(r[m]=='positive_four' for m in MODELS)>=2 and all(r[m]!='nonpositive' for m in MODELS) for r in missing)}")
        report("")
    # Explicit separate priority lists are a comparison aid, never a new address filter.
    shortlist = [r for r in out if r["NUBASE2026"]=="absent" and
                 sum(r[m]=="positive_four" for m in MODELS)>=2 and all(r[m]!="nonpositive" for m in MODELS)]
    write("current_priority.csv",list(out[0]),shortlist)
    (HERE/"current_comparison_summary.txt").write_text("\n".join(lines)+"\n",encoding="utf-8")
    print("\n".join(lines))

if __name__=="__main__":
    main()
