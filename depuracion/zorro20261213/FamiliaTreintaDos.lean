/- El encuentro después de los dos pares es la primera fecha de F.
   La misma familia admite cualquier longitud de la racha final. -/
import VecinoAnterior
namespace RamaImpar.Dos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

def familia32 (t : Nat) := 2854174111+2^32*t

theorem paridadAlzada {h H n t : Nat} (a : h<H) :
    iterar h (n+2^H*t)%2=iterar h n%2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show h+1≤H by omega)
  rw [Nat.pow_add,Nat.pow_succ, Nat.mul_assoc (2^h*2),Nat.mul_assoc (2^h),
      (alzar h n _).1,←Nat.mul_assoc (3^_),Nat.mul_right_comm (3^_) 2]
  omega

def Admitido32 (t : Nat) : Prop :=
  t%9=0 ∨ t%9=2 ∨ t%9=3 ∨ t%9=5 ∨ t%9=8

theorem pertenece32 {t : Nat} (a : Admitido32 t) :
    (familia32 t)%589824 ∈ QuinceMenos.pendientes := by
  unfold Admitido32 at a
  have b : (familia32 t)%589824=15775 ∨ (familia32 t)%589824=343455 ∨
      (familia32 t)%589824=212383 ∨ (familia32 t)%589824=540063 ∨
      (familia32 t)%589824=146847 := by
    unfold familia32
    have e : t=t%9+9*(t/9) := (Nat.mod_add_div _ _).symm
    rw [e]
    rcases a with a|a|a|a|a <;> rw [a] <;> omega
  rcases b with b|b|b|b|b <;> rw [b] <;> decide +kernel

theorem separada32 (t : Nat) :
    Separados (familia32 t) 32 ∧ iterar 31 (familia32 t)%2=1 := by
  have c : (List.range 16).all (fun i =>
      iterar (16+i) 2854174111%2 == (if i=1 ∨ i=4 ∨ i=7 ∨ i=10 ∨ i=14 then 0 else 1))=true := by
    decide +kernel
  have v : ∀ i, 16≤i → i<32 → iterar i (familia32 t)%2 =
      (if i=17 ∨ i=20 ∨ i=23 ∨ i=26 ∨ i=30 then 0 else 1) := by
    intro i b g
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b
    have u := List.all_eq_true.mp c k (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at u
    unfold familia32
    rw [paridadAlzada g,u]
    split <;> split <;> omega
  refine ⟨?_,by rw [v 31 (by decide) (by decide)]; decide⟩
  intro i b h f
  rw [v i b h] at f
  split at f <;> try omega
  refine ⟨by omega,?_⟩
  intro j g a l
  rw [v j g (by omega)] at l
  split at l <;> omega

theorem prefijo32 {L q t : Nat} (e : iterar 32 (familia32 t)+1=2^(L+1)*q) :
    Separados (familia32 t) (32+(L+1)+1) := by
  obtain ⟨a,f⟩ := separada32 t
  have c : ∀ i, 32≤i → i<32+(L+1) → iterar i (familia32 t)%2=1 := by
    intro i u l
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [Salidas.sumar]
    exact (racha _ _).mpr ⟨q,e⟩ i (by omega)
  intro i b g r
  by_cases y : i<32
  · exact a i b y r
  have v : 32+(L+1)≤i := by
    by_cases d : i<32+(L+1)
    · have := c i (by omega) d; omega
    omega
  refine ⟨by omega,?_⟩
  intro j h l u
  by_cases z : j<32
  · by_cases w : j=31
    · subst j; omega
    omega
  have := c j (by omega) (by omega)
  omega

theorem primera32 {L q t : Nat} (p : Admitido32 t) (e : iterar 32 (familia32 t)+1=2^(L+1)*q)
    (d : 3^(L+1)*q%4=1) :
    (∀ h, 16<h → h<32+(L+1+2) → Falla (familia32 t) h) ∧
    Directa (familia32 t) (32+(L+1+2)) ∧
    iterar (27+(L+1+2)) (2408209407+3623878656*t)=iterar (32+(L+1+2)) (familia32 t) := by
  have v := vecinoTreintaDos t
  have f := (dosDesdeMenosUno e d).1
  have a : iterar 32 (familia32 t)-1=iterar 27 (2408209407+3623878656*t) := by
    unfold familia32
    rw [←v.2.1,Nat.add_sub_cancel]
  rw [a,←Salidas.sumar,←Salidas.sumar] at f
  exact ⟨fun h l u => prefijoVariable (pertenece32 p) (prefijo32 e) h l (by omega),
    cierraDesdeVecino v.2.2 e d,f⟩

#print axioms pertenece32
#print axioms separada32
#print axioms prefijo32
#print axioms primera32
end RamaImpar.Dos
