"""Recount the verdicts for E13102 => E12294 in SAIR's published final research batch."""

from collections import Counter
from itertools import product
import json
import subprocess
from urllib.parse import urlencode


API = ("https://api.sair.foundation/api/stage2/competitions/"
       "mathematics-distillation-challenge-equational-theories-stage2/official-results")


def records(track, model, *, team=None):
    params = {"source": "order5_research", "track": track, "modelId": model, "page": 1,
              "pageSize": 200 if team else 100}
    if team is None:
        params.update(sort="rank", order="asc")
    url = f"{API}/teams/{team}" if team else API
    raw = subprocess.check_output(["curl", "-fsS", "--max-time", "60", f"{url}?{urlencode(params)}"])
    batch = json.loads(raw)["data"]
    if batch["batchId"] != "s2eval-order5-hard-final-r1" or not batch["isFinal"]:
        raise ValueError("The API returned a different batch")
    items = batch["problems"] if team else batch["items"]
    if len(items) != batch["total"] or batch["totalPages"] != 1:
        raise ValueError("Incomplete results")
    return items


def main():
    entries = []
    results = Counter()
    for track, model in product(("solo", "marathon"), ("openai-gpt-oss-120b", "google-gemma-4-31b-it")):
        for entry in records(track, model):
            entries.append(entry["participationId"])
            if entry["score"] > 0:
                details = records(track, model, team=entry["teamId"])
                row, = (r for r in details if (r["equation1Id"], r["equation2Id"]) == (13102, 12294))
                results[row["result"]] += 1
                print(track, model, entry["teamNumber"], row["result"])
    if len(set(entries)) != len(entries):
        raise ValueError("Duplicate participation records")
    print(f"{len(entries)} records, {sum(results.values())} with a positive score, "
          f"row 0034 verdicts {dict(results)}")


if __name__ == "__main__":
    main()
