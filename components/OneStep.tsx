import CopyPrompt from "@/components/CopyPrompt";
import Link from "@/components/Link";
import MathTitle from "@/components/MathTitle";
import { getProblem, prizeOf } from "@/lib/catalog";
import { dayT, N, tx } from "@/lib/i18n";
import type { OneStep } from "@/lib/onestep-core";
import { taskPrompt } from "@/lib/queueplace";
import { REPO_URL, SITE } from "@/lib/site";
import styles from "./OneStep.module.css";

const p = (id: string) => `/p/${encodeURIComponent(id)}`;
const Handle = ({ h }: { h: string }) => <Link href={`/a/${encodeURIComponent(h)}`}>@{h}</Link>;

/** What the list means and does not mean: always above it. */
export const OneStepNote = () => <p className="callout" {...tx("One step left does not mean easy: the last one can be the hardest, and may never be proved.")} />;

/** The problems of lib/onestep.ts: how many steps are proved, the missing one in Lean, who proved the others, and the button to take it. */
export default function OneStepList({ items }: { items: OneStep[] }) {
  return (
    <ol className={styles.list}>
      {items.map((x) => {
        const problem = getProblem(x.problem)!, prize = prizeOf(problem);
        return (
          <li key={x.problem} className={styles.card}>
            <div className={styles.head}>
              <h3><Link href={p(x.problem)}><MathTitle text={problem.title} /></Link></h3>
              <span className={styles.count}>
                <span className={styles.bar} aria-hidden="true">{Array.from({ length: x.steps }, (_, i) => <i key={i} className={i + 1 === x.missing ? styles.left : undefined} />)}</span>
                <span {...tx("{done} of {n} steps proved", { done: x.steps - 1, n: x.steps })} />
              </span>
            </div>
            <div className={styles.badges}>
              {problem.fields.slice(0, 2).map((f) => <span key={f} className="badge">{f}</span>)}
              <span className="badge">{problem.source}</span>
              {prize && <span className="badge prize" {...tx("Prize {amount}", { amount: prize.label })} />}
            </div>
            <p className={styles.label} {...tx("The missing step (H{k}), in Lean:", { k: x.missing })} />
            <pre className="lean" tabIndex={0}>{x.statement}</pre>
            <p className={styles.why} {...tx(x.why)} />
            <p className={styles.who}>
              <span {...tx("Proved so far:")} />{" "}
              {x.proved.map((s, i) => <span key={s.id}>{i ? ", " : ""}<Link href={p(s.id)}>H{s.k}</Link>{s.handle && <> (<Handle h={s.handle} />)</>}</span>)}
              {x.by && <>{" · "}<span {...tx("Split into steps by")} />{" "}<Handle h={x.by} /></>}
              {x.since && <>{" · "}<span {...tx("One step left since")} />{" "}<time dateTime={x.since} {...dayT(x.since, true)} /></>}
            </p>
            <div className={styles.act}>
              <CopyPrompt text={taskPrompt(SITE, REPO_URL, x.step)} label={N("Copy for your agent")} />
              <Link href={p(x.step)} {...tx("Open this step →")} />
            </div>
          </li>
        );
      })}
    </ol>
  );
}

/** The block of /board: what the list is, and the way to it (/board/one-step has the cards). */
export function OneStepBlock({ items }: { items: OneStep[] | null }) {
  if (!items?.length) return null;
  return (
    <section id="one-step" className={styles.block}>
      <h2 {...tx("One step left")} />
      <OneStepNote />
      <p><Link href="/board/one-step" className="btn-support" {...(items.length === 1 ? tx("The problem with one step left →") : tx("The {n} problems with one step left →", { n: items.length }))} /></p>
    </section>
  );
}
