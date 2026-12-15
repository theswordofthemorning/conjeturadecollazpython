/- Optimalidad uniforme del presupuesto de cuatro pasos del visitante. -/
import VisitaVecinas
namespace Franjas.Cuatro
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def semilla : Nat := 40563962315142332239667407808052404066081787
def ejemplo (t : Nat) := semilla+2^145*(27*t)

def Seguro (n x : Nat) :=
  n≤x ∧ (x%3=2 → 3*n+1≤2*x) ∧ (x%9=8 → 9*n+5≤4*x) ∧
    (x%9=4 → 9*n+5≤8*x) ∧ (x%27=26 → 27*n+19≤8*x)

theorem excluye {n x j m : Nat} (s : Seguro n x) (h : j≤3) (a : 0<m)
    (b : m<n) : iterar j m ≠ x := by
  intro e
  subst x
  have r : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases r with rfl|rfl|rfl|rfl <;> simp only [Seguro,iterar] at s
  · omega
  · rcases marcha m with h|h <;> omega
  · rcases marcha m with h|h <;> rcases marcha (T m) with u|u <;> omega
  · rcases marcha m with h|h <;> rcases marcha (T m) with u|u <;>
      rcases marcha (T (T m)) with v|v <;> omega

def razon (i n : Nat) := 3^peso i n * 2^(145-i)

theorem fisico {i : Nat} (n t : Nat) (h : i≤145) :
    iterar i (n+2^145*(27*t)) = iterar i n + razon i n*(27*t) ∧
    peso i (n+2^145*(27*t)) = peso i n := by
  have e := alzar i n (2^(145-i)*(27*t))
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le h] at e
  unfold razon
  rw [Nat.mul_assoc]
  exact e

def prueba (i : Nat) : Bool :=
  let x := iterar i semilla
  let y := iterar i (semilla+1)
  let u := razon i semilla
  let v := razon i (semilla+1)
  (semilla ≤ x && 2^145 ≤ u && 2*x ≤ 17*semilla && 2*u ≤ 17*2^145 &&
    2*y ≤ 17*semilla && 2*v ≤ 17*2^145) &&
  (i == 145 || (x<y && u≤v) || (y<x && v≤u)) &&
  (140 ≤ i ||
    ((x%3 != 2 || (3*semilla+1 ≤ 2*x && 3*2^145 ≤ 2*u)) &&
     (x%9 != 8 || (9*semilla+5 ≤ 4*x && 9*2^145 ≤ 4*u)) &&
     (x%9 != 4 || (9*semilla+5 ≤ 8*x && 9*2^145 ≤ 8*u)) &&
     (x%27 != 26 || (27*semilla+19 ≤ 8*x && 27*2^145 ≤ 8*u))))

set_option maxHeartbeats 15000000 in
theorem tabla : (List.range 146).all prueba = true := by decide +kernel

theorem trasladar (i t : Nat) (hi : i≤145) :
    Marco (ejemplo t) (iterar i (ejemplo t)) (iterar i (ejemplo t+1)) ∧
    (i<145 → iterar i (ejemplo t) ≠ iterar i (ejemplo t+1)) ∧
    (i<140 → Seguro (ejemplo t) (iterar i (ejemplo t))) := by
  have e := List.all_eq_true.mp tabla i (List.mem_range.mpr (by omega))
  simp only [prueba,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    bne_iff_ne,beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨x,u⟩,y⟩,v⟩,z⟩,w⟩,ne⟩,s⟩ := e
  have j : ejemplo t+1=semilla+1+2^145*(27*t) := by unfold ejemplo; omega
  rw [j]
  unfold ejemplo
  rw [(fisico semilla t hi).1,(fisico (semilla+1) t hi).1]
  have a := Nat.mul_le_mul_right (27*t) u
  have b := Nat.mul_le_mul_right (27*t) v
  have c := Nat.mul_le_mul_right (27*t) w
  simp only [Nat.mul_assoc] at b c
  refine ⟨?_,?_,?_⟩
  · unfold Marco
    omega
  · intro h
    rcases ne with (g|⟨l,r⟩)|⟨l,r⟩
    · omega
    · have := Nat.mul_le_mul_right (27*t) r
      omega
    · have := Nat.mul_le_mul_right (27*t) r
      omega
  · intro h
    rcases s with s|⟨⟨⟨d,f⟩,g⟩,k⟩
    · omega
    have r : razon i semilla*(27*t)=27*(razon i semilla*t) := by ac_rfl
    refine ⟨by omega,?_,?_,?_,?_⟩

    · intro m
      rcases d with p|⟨p,q⟩
      · omega
      have b' := Nat.mul_le_mul_right (27*t) q
      simp only [Nat.mul_assoc] at b'
      omega
    · intro m
      rcases f with p|⟨p,q⟩
      · omega
      have b' := Nat.mul_le_mul_right (27*t) q
      simp only [Nat.mul_assoc] at b'
      omega
    · intro m
      rcases g with p|⟨p,q⟩
      · omega
      have b' := Nat.mul_le_mul_right (27*t) q
      simp only [Nat.mul_assoc] at b'
      omega
    · intro m
      rcases k with p|⟨p,q⟩
      · omega
      have b' := Nat.mul_le_mul_right (27*t) q
      simp only [Nat.mul_assoc] at b'
      omega

theorem vueltas (i t : Nat) (hi : i≤145) :
    En (ejemplo t) i Vecinos ↔ En semilla i Vecinos := by
  have j : ejemplo t+1=semilla+1+2^145*(27*t) := by unfold ejemplo; omega
  unfold En Vecinos
  rw [j]
  unfold ejemplo
  rw [(fisico semilla t hi).1,(fisico (semilla+1) t hi).1,
      (fisico semilla t hi).2,(fisico (semilla+1) t hi).2]
  by_cases p : peso i semilla = peso i (semilla+1)
  · unfold razon
    rw [p]
    omega
  · omega

theorem cuatroNecesarios (t : Nat) :
    0<ejemplo t ∧ Llega (ejemplo t) (ejemplo t) (ejemplo t+1) 0 0 145 ∧
    (∀ i<145, iterar i (ejemplo t) ≠ iterar i (ejemplo t+1)) ∧
    En (ejemplo t) 140 Vecinos ∧
    (∀ i, 0<i → i<140 → ¬En (ejemplo t) i Vecinos) ∧
    (∀ i<140, ∀ m, 0<m → m<ejemplo t → ∀ j≤3, iterar j m ≠ iterar i (ejemplo t)) := by
  refine ⟨by unfold ejemplo semilla; omega,⟨fun i h => (trasladar i t h).1,?_⟩,
    fun i h => (trasladar i t (by omega)).2.1 h,
    (vueltas 140 t (by decide)).mpr ?_,?_,?_⟩
  · have j : ejemplo t+1=semilla+1+2^145*(27*t) := by unfold ejemplo; omega
    rw [j]
    unfold ejemplo
    rw [(fisico semilla t (by decide : 145≤145)).1,
        (fisico (semilla+1) t (by decide : 145≤145)).1,
        (fisico semilla t (by decide : 145≤145)).2,
        (fisico (semilla+1) t (by decide : 145≤145)).2]
    unfold razon
    rw [show iterar 145 semilla=iterar 145 (semilla+1) by decide +kernel,
        show peso 145 semilla=peso 145 (semilla+1) by decide +kernel]
    exact ⟨rfl,rfl⟩
  · unfold En Vecinos
    decide +kernel
  · intro i a b e
    have v := (vueltas i t (by omega)).mp e
    unfold En Vecinos at v
    have r : (List.range 140).all (fun i => i==0 || peso i semilla != peso i (semilla+1)
        || iterar i (semilla+1) != iterar i semilla + 1) = true := by decide +kernel
    have h := List.all_eq_true.mp r i (List.mem_range.mpr b)
    simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
    omega
  · intro i hi m a b j h
    exact excluye ((trasladar i t (by omega)).2.2 hi) h a b

#print axioms excluye
#print axioms cuatroNecesarios
end Franjas.Cuatro
