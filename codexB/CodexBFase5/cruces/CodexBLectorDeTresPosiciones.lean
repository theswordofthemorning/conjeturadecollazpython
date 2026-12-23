import CodexBEscapeEnUnSoloRecorrido

/- Codex B · R239. Busca un prefijo que conserve saldo
   no negativo y evite todos los regresos de saldo mayor.
   Una lectura recuerda una, dos o tres letras, según b. -/
namespace CodexBLectorDeTresPosiciones
open CodexBCincoLetras (Letra tipo numero)
open CodexBCincoLetras.Letra
set_option maxHeartbeats 1350000

abbrev Registro := List (ℕ × ℕ)

def alguna (g : Letra → Bool) := g A || g B || g C || g D || g E

def clave (b : ℕ) (a u v : Letra) :=
  if b=0 then numero a else if b=1 then 5*numero a+numero u
  else 25*numero a+5*numero u+numero v

def paga (s : ℕ) (a u : Letra) : Option ℕ :=
  match a with
  | A | D => if tipo u=8 then some (s+957) else if 679≤s then some (s-679) else none
  | B => if tipo u=8 ∧ 2315≤s then some (s-2315) else none
  | C => if tipo u=2 then (if 3951≤s then some (s-3951) else none)
         else if 6544≤s then some (s-6544) else none
  | E => if tipo u=2 ∧ 3272≤s then some (s-3272) else none

def abierta (a : Letra) : Option ℕ → Bool
  | none => false
  | some s => match a with
    | A | D => true
    | B => decide (2315≤s)
    | C => decide (3951≤s)
    | E => decide (3272≤s)

def sigue (k s : ℕ) : Registro → Bool
  | [] => true
  | (v,h)::L => (if k=v then decide (s≤h) else true) && sigue k s L

def busca (b : ℕ) : ℕ → Letra → Letra → ℕ → Registro → Bool
  | 0,_,_,_,_ => true
  | n+1,a,u,s,L =>
    match paga s a u with
    | none => false
    | some t => alguna fun v =>
      abierta v (paga t u v) && sigue (clave b a u v) s L &&
        busca b n u v t ((clave b a u v,s)::L)

def prueba (b n : ℕ) := alguna fun a=>alguna fun u=>busca b n a u 0 []

theorem alguna_de {f : Letra → Bool} (a : Letra) (h : f a=true) : alguna f=true := by
  cases a <;> simp [alguna,h]

theorem acepta {k s : ℕ} {L : Registro}
    (h : ∀ v∈L, k=v.1 → s≤v.2) : sigue k s L=true := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    obtain ⟨a,t⟩ := v
    rw [sigue,Bool.and_eq_true]
    refine ⟨?_,ih (fun v q=>h v (List.mem_cons_of_mem _ q))⟩
    split
    next e => exact decide_eq_true (h (a,t) (by simp) e)
    rfl

theorem queda {s t : ℕ} {a u : Letra} (h : paga s a u=some t) :
    abierta a (some s)=true := by
  cases a <;> unfold paga at h <;> try rfl
  all_goals split_ifs at h <;> simp at h <;> simp [abierta] <;> omega

theorem descarta_una : prueba 0 3=false := by decide +kernel
theorem descarta_dos : prueba 1 5=false := by decide +kernel

end CodexBLectorDeTresPosiciones
#print axioms CodexBLectorDeTresPosiciones.alguna_de
#print axioms CodexBLectorDeTresPosiciones.acepta
#print axioms CodexBLectorDeTresPosiciones.queda
#print axioms CodexBLectorDeTresPosiciones.descarta_una
#print axioms CodexBLectorDeTresPosiciones.descarta_dos

