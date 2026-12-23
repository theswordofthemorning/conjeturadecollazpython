import CodexBNueveCopias
import CodexBRelojV

/- Codex B · El primer encuentro con el mismo reloj de C para dos
   V consecutivas sólo puede ocurrir a partir de ocho pasos.
   Caracterización exacta de todos los pares que logran esa fecha. -/
namespace CodexBPrimeraSeguidas
open IgualdadIdentitaria CodexBPrimeraV CodexBVRepetidas CodexBOchoPasos
open CodexBTrazo CodexBTablasV CodexBDosCopias
variable {n i : ℕ}

def factor : ℕ → ℕ → ℕ
  | 0,_ => 1
  | d+1,x => factor d (paso x) * (if x%2=0 then 1 else 6)

theorem escala (d x k : ℕ) :
    camino d (x+2^d*k)=camino d x+factor d x*k := by
  induction d generalizing x k with
  | zero => simp [factor,camino]
  | succ d ih =>
    have e : paso (x+2^(d+1)*k)=paso x+2^d*((if x%2=0 then 1 else 6)*k) := by
      rw [pow_succ',mul_assoc]
      by_cases p : x%2=0
      · rw [paso_par (by omega),paso_par p,ite_eq_left p,one_mul]
        omega
      rw [paso_impar (by omega),paso_impar (by omega),ite_eq_right p]
      ring
    rw [Nat.add_comm d 1,camino_suma,camino_suma 1 d x]
    change camino d (paso (x+2^(1+d)*k))=camino d (paso x)+factor (1+d) x*k
    rw [Nat.add_comm 1 d,e,ih,factor,mul_assoc]

def separa (r : ℕ) :=
  (camino 8 (V r)<camino 8 (V (r+1)) ∧ factor 8 (V r)≤factor 8 (V (r+1))) ∨
  (camino 8 (V (r+1))<camino 8 (V r) ∧ factor 8 (V (r+1))≤factor 8 (V r))

instance (r : ℕ) : Decidable (separa r) := by unfold separa;infer_instance

theorem caracteriza (n : ℕ) :
    camino 8 (V n)=camino 8 (V (n+1)) ↔ n%64=24 := by
  constructor
  · intro h
    by_contra l
    have t : ∀ r : Fin 128, r.val%64≠24 → separa r.val := by decide +kernel
    have u : separa (n%128) := t ⟨_,Nat.mod_lt n (by decide)⟩ (by change (n%128)%64≠24;omega)
    let k := 3*(n/128)
    have v (a : ℕ) : V (n+a)=V (n%128+a)+2^8*k := by unfold V k;omega
    have f : V n=V (n%128)+2^8*k := v 0
    rw [f,v 1,escala,escala] at h
    rcases u with ⟨p,q⟩|⟨p,q⟩ <;> have := Nat.mul_le_mul_right k q <;> omega
  intro r
  have e : n=64*(n/64)+24 := by omega
  obtain ⟨s,t,_⟩ := seguidas (n/64)
  rw [←e] at s t
  rw [←s,←t,(ocho _).1,(ocho _).2.1]

theorem minimo (l : camino i (V n)=camino i (V (n+1))) : 8 ≤ i := by
  by_contra! h
  have u := igual l (8-i)
  rw [Nat.add_sub_of_le h.le] at u
  have e : n=64*(n/64)+24 := by have := (caracteriza _).mp u;omega
  obtain ⟨s,t,_⟩ := seguidas (n/64)
  rw [←e] at s t
  rw [←s,←t] at l
  exact h.ne ((ocho _).2.2 _ h.le _ h.le l).1

theorem ejemplo :
    aplica 23 5 lista23 13=471768 ∧
    V 13=82 ∧ camino 1 27=82 ∧
    A 7371=2830612 ∧ B 7371=2830618 ∧ centro 7371=398056 ∧
    centro 24879=4^7*82 ∧
    Trazo 23 5 2830612 82 ∧ Trazo 23 5 2830618 82 ∧
    camino 28 2830612=82 ∧ camino 28 2830618=82 := by decide +kernel

end CodexBPrimeraSeguidas
#print axioms CodexBPrimeraSeguidas.caracteriza
#print axioms CodexBPrimeraSeguidas.minimo
#print axioms CodexBPrimeraSeguidas.ejemplo
