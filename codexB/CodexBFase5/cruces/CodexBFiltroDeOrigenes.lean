import CodexBFechaDelRelevo

/- Codex B · Filtro de exclusión común a todos los árboles inversos.
   Si falla un test, el punto no puede ser una imagen de W a fecha 16.
   Un positivo necesita además un viajero explícito. -/
namespace CodexBFiltroDeOrigenes
open Salidas (iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero en)
open QuinceMenos (pendientes)
open Lean Elab Tactic
set_option maxHeartbeats 200000000
set_option maxRecDepth 70000
set_option Elab.async false

abbrev Tabla := List (ℕ × ℕ)
def prepara (s k : ℕ) (xs : List ℕ) : Tabla :=
  (List.range k).map fun i=>
    let m := s-i
    (m,xs.foldl (fun a x=>a ||| (1 <<< (x%m))) 0)

def prelim : Tabla := by
  run_tac closeMainGoal `prelim (toExpr
    (prepara 8192 6 (pendientes.map (fun r=>iterar 16 r%1594323))))

def produce : List (ℕ × Tabla) :=
  (List.range 6).map fun i=>
    let p := i+11
    (3^(2+p), prepara 16384 10 ((pendientes.filter (fun r=>peso 16 r==p)).map (iterar 16)))

def tablas : List (ℕ × Tabla) := by run_tac closeMainGoal `tablas (toExpr produce)
def acepta (t : Tabla) (x : ℕ) := t.all fun p=>p.2.testBit (x%p.1)

def posible (x : ℕ) :=
  acepta prelim (x%1594323) && tablas.any (fun t=>acepta t.2 (x%t.1))

def cumple (r : ℕ) :=
  let g := iterar 16 r
  let m := 3^(2+peso 16 r)
  decide (1594323∣m) && acepta prelim (g%1594323) &&
     tablas.any (fun t=>t.1==m && acepta t.2 (g%m))

theorem todas : pendientes.all cumple=true := by decide +kernel

attribute [local irreducible] Salidas.T iterar peso pendientes acepta tablas prelim
theorem necesaria {w : ℕ} (p : viajero w) : posible (iterar 16 w)=true := by
  let r := w%589824
  let m := 3^(2+peso 16 r)
  have f := List.all_eq_true.mp todas r p
  simp only [cumple,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at f
  obtain ⟨⟨d,u⟩,t,a,b,c⟩ := f
  have e : iterar 16 w ≡ iterar 16 r [MOD m] :=
    (CodexBResiduoTrazo.expresa (J:=16) (K:=2) (Nat.mod_lt w (by decide)) rfl).2
  rw [posible,Bool.and_eq_true,List.any_eq_true,show iterar 16 w%1594323=iterar 16 r%1594323
    from e.of_dvd d]
  exact ⟨u,t,a,by rw [b];exact (congrArg (acepta t.2) e).trans c⟩

end CodexBFiltroDeOrigenes
#print axioms CodexBFiltroDeOrigenes.todas
#print axioms CodexBFiltroDeOrigenes.necesaria
