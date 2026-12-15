/- Gatas y Ratón. Separar las visitas en la lista de candidatas.
   El índice n es el de la última visita, numerando desde cero. -/
import DensidadLocal
namespace Franjas.Orden
open Frecuencia
set_option maxHeartbeats 5000000

def Separa (f : Nat → Nat) (n u s : Nat) :=
  ∀ j, j+u≤n → s+f j≤f (j+u)

theorem iterarSaltos {f : Nat → Nat} {n u s : Nat} (r : Separa f n u s)
    (k j : Nat) (h : j+k*u≤n) : f j+k*s≤f (j+k*u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at h
    have t := r (j+k*u) h
    have v := ih (by omega)
    rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc j]
    omega

theorem maximo {f : Nat → Nat} {m n u s : Nat} (r : Separa f n u s)
    (estricta : ∀ i j, i<j → j≤n → f i<f j) (fin : f n=m*s) : n≤m*u := by
  by_cases t : m*u<n
  · have c := iterarSaltos r m 0 (by omega)
    have d := estricta (m*u) n t (by omega)
    rw [Nat.zero_add] at c
    omega
  omega

theorem rigida {f : Nat → Nat} {m u s : Nat} (r : Separa f (m*u) u s)
    (fin : f (m*u)=m*s) (j : Nat) (h : j≤m) : f (j*u)=j*s := by
  have t : j*u+(m-j)*u=m*u := by rw [←Nat.add_mul,Nat.add_sub_of_le h]
  have v : j*s+(m-j)*s=m*s := by rw [←Nat.add_mul,Nat.add_sub_of_le h]
  have b := iterarSaltos r j 0 (by omega)
  have a := iterarSaltos r (m-j) (j*u) (by omega)
  rw [t,fin] at a
  rw [Nat.zero_add] at b
  omega

theorem entreBloques {f : Nat → Nat} {m u s j a : Nat} (r : Separa f (m*u) u s)
    (h : j+1≤m) (i : a<u) :
    f (j*u+a) - j*s ≤ f ((j+1)*u+a) - (j+1)*s ∨ j+1=m := by
  by_cases t : j+1=m
  · exact .inr t
  have w := Nat.mul_le_mul_right u (by omega : j+1+1≤m)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at w
  have c := r (j*u+a) (by omega)
  left
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul,
      show j*u+u+a=j*u+a+u by omega]
  omega

-- T k es la fecha de la candidata k. El cociente de fases se expresa
-- usando el número de saltos de once en cada segmento.
def Calendario (T : Nat → Nat) :=
  ∀ i s, ∃ b≤s, T (i+s)=T i+8*s+3*b ∧ Frecuencia.admisible s b

theorem tabla : (List.range 15).all (fun s => (List.range (s+1)).all fun b =>
    !Frecuencia.admisible s b || decide (
      (s≤6 → 8*s+3*b≤57) ∧ (s=7 → 8*s+3*b=65 ∨ 8*s+3*b=68) ∧
      (s=14 → 8*s+3*b≤133))) := by decide +kernel

theorem limites {T : Nat → Nat} (c : Calendario T) (i j : Nat) (h : i≤j) :
    (j<i+7 → T j≤T i+57) ∧ (i+7≤j → T i+65≤T j) ∧
    (j=i+14 → T j≤T i+133) := by
  obtain ⟨b,v,e,a⟩ := c i (j-i)
  rw [Nat.add_sub_of_le h] at e
  by_cases t : j-i<15
  · have z := List.all_eq_true.mp (List.all_eq_true.mp tabla (j-i)
      (List.mem_range.mpr t)) b (List.mem_range.mpr (by omega))
    simp only [a,Bool.not_true,Bool.false_or,decide_eq_true_eq] at z
    by_cases g : j-i=8
    · have w : b≠0 := by
        intro l
        rw [l,g] at a
        contradiction
      omega
    omega
  omega

theorem corte {T f : Nat → Nat} {n t : Nat} (c : Calendario T)
    (e : ∀ i j, i<j → j≤n → f i<f j) (l : 58≤t) (h : t≤65) :
    Separa (T ∘ f) n 3 t ↔ Separa f n 3 7 := by
  have z (j) (a : j+3≤n) := limites c (f j) (f (j+3)) (Nat.le_of_lt (e _ _ (by omega) a))
  simp only [Separa,Function.comp_apply]
  constructor
  · intro p j a
    have := z j a
    have := p j a
    omega
  intro p j a
  have := z j a
  have := p j a
  omega

theorem sesentaSeis {T f : Nat → Nat} {m : Nat} (c : Calendario T) (v : 2≤m)
    (e : ∀ i j, i<j → j≤m*3 → f i<f j) (fin : f (m*3)=m*7) :
    ¬Separa (T ∘ f) (m*3) 3 66 := by
  intro h
  have sin : Separa (T ∘ f) (m*3) 3 65 := by
    intro j b
    have := h j b
    omega
  have r := (corte c e (by decide) (by decide : 65≤65)).mp sin
  have b := rigida r fin 0 (by omega)
  have d := rigida r fin 2 v
  change f 0=0 at b
  change f 6=14 at d
  obtain ⟨w,hw,t,g⟩ := c 0 7
  obtain ⟨x,hx,u,k⟩ := c 7 7
  have p (y : Nat) (ly : y≤7) (z : Frecuencia.admisible 7 y) : 8*7+3*y=65 ∨ 8*7+3*y=68 := by
    have o := List.all_eq_true.mp (List.all_eq_true.mp tabla 7
      (List.mem_range.mpr (by decide))) y (List.mem_range.mpr (by omega))
    simp only [z,Bool.not_true,Bool.false_or,decide_eq_true_eq] at o
    exact o.2.1 trivial
  have y := h 0 (by omega)
  have z := h 3 (by omega)
  have b3 := rigida r fin 1 (by omega)
  change f 3=7 at b3
  change 66+T (f 0)≤T (f 3) at y
  change 66+T (f 3)≤T (f 6) at z
  rw [b,b3] at y
  rw [b3,d] at z
  change T 7=T 0+8*7+3*w at t
  change T 14=T 7+8*7+3*x at u
  have a1 := p w hw g
  have a2 := p x hx k
  have := (limites c 0 14 (by decide)).2.2 rfl
  omega

#print axioms maximo
#print axioms rigida
#print axioms entreBloques
#print axioms corte
#print axioms sesentaSeis
end Franjas.Orden
