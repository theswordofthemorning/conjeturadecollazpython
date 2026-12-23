import CodexBAlineacion

/- Codex B · Copias en la rejilla. Sobre cualquier destino alto de
   numerador unidad en 3 hay bloques de paso 1 y peso común, incluso
   cuando el destino es racional no entero. -/
namespace CodexBCopiasRejilla
open Salidas (iterar T)
open Reinicios (peso)
open CodexBTrazo (Trazo)
open CodexBAlineacion (U llega impares Brazo)
variable {d x y z a b i j p q n r : ℕ}

theorem paso (o : Odd d) (x s : ℕ) :
    (d*x+2*s)%2=x%2 ∧ U d (d*x+2*s)=d*T x+3^(x%2)*s := by
  have g : d%2=1 := by obtain ⟨c,f⟩ := o;omega
  have u : (d*x+2*s)%2=x%2 := by
    rw [Nat.add_mul_mod_self_left,Nat.mul_mod,g,one_mul,Nat.mod_mod]
  refine ⟨u,?_⟩
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · have l : 2*(x/2)=x := by omega
    have t : d*x=2*(d*(x/2)) := by rw [mul_left_comm 2,l]
    rw [U,u,T,h,pow_zero,one_mul]
    split_ifs <;> omega
  have l : 2*((3*x+1)/2)=3*x+1 := by omega
  have t : 3*(d*x+2*s)+d=2*(d*((3*x+1)/2))+6*s := by
    rw [mul_left_comm 2,l];ring
  rw [U,u,T,h,pow_one,ite_eq_right (by decide : ¬1=0),ite_eq_right (by decide : ¬1=0),t]
  omega

theorem alza (o : Odd d) (n x s : ℕ) :
    llega d n (d*x+2^n*s)=d*iterar n x+3^(peso n x)*s ∧
    impares d n (d*x+2^n*s)=peso n x := by
  induction n generalizing x s with
  | zero => simp [llega,impares,iterar,peso]
  | succ n f =>
    rw [pow_succ',mul_assoc,llega,impares,iterar,peso,
      (paso o x _).1,(paso o x _).2,mul_left_comm (3^(x%2)) (2^n),
      (f _ _).1,(f _ _).2]
    constructor
    · rw [pow_add]
      ring
    omega

theorem copia (o : Odd d) (h : Trazo j p x y) (s : ℕ) :
    Brazo d j p (d*x+2^j*s) (d*y+3^p*s) := by
  have g := alza o j x s
  rwa [h.1,h.2] at g

theorem entero (o : Odd d) (h : Trazo j p x y) : Brazo d j p (d*x) (d*y) := by
  simpa using copia o h 0

theorem origen (c : d.Coprime 3) (g : 0<p) (b : a%3≠0) (l : d*3^p ≤ a) :
    ∃ r<3^p, r%3≠0 ∧ ∃ s, a=d*r+3^p*s := by
  obtain ⟨v,f,h⟩ := Nat.chineseRemainder (c.pow_right p) 0 a
  obtain ⟨m,rfl⟩ := Nat.modEq_zero_iff_dvd.mp f
  have t := ((Nat.mod_modEq m (3^p)).mul_left d).trans h
  have k : m%3^p < 3^p := Nat.mod_lt _ (by positivity)
  have e := (Nat.mul_le_mul_left d k.le).trans l
  obtain ⟨s,u⟩ := (Nat.modEq_iff_dvd' e).mp t
  refine ⟨_,k,?_,s,by omega⟩
  intro w
  have q := t.of_dvd (dvd_pow_self 3 (by omega : p≠0))
  exact b (Nat.modEq_zero_iff_dvd.mpr (q.dvd_iff (dvd_refl _)|>.mp
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero w) d)))

theorem intervalo (o : Odd d) (c : d.Coprime 3) (L : ℕ) :
    ∃ W, ∀ p≥W, ∃ H, ∀ j≥H, ∀ a, a%3≠0 → d*3^p ≤ a →
    ∃ b, ∀ i≤L, Brazo d j p (b+d*i) a := by
  obtain ⟨W,f⟩ := CodexBFilasEnteras.todas (by decide : 0<1) L
  refine ⟨W+1,fun p u=>?_⟩
  obtain ⟨H,h⟩ := f p (by omega)
  refine ⟨H,fun j l a g e=>?_⟩
  obtain ⟨r,_,v,s,z⟩ := origen c (by omega : 0<p) g e
  have t : 0<r := by omega
  obtain ⟨m,_,q⟩ := h j l r v 0 (by simp;positivity)
  refine ⟨d*m+2^j*s,fun i w=>?_⟩
  have k := copia o (q i w 0 (by decide)) s
  rw [one_mul,zero_add,mul_add,add_right_comm,←z] at k
  exact k

end CodexBCopiasRejilla
#print axioms CodexBCopiasRejilla.alza
#print axioms CodexBCopiasRejilla.copia
#print axioms CodexBCopiasRejilla.entero
#print axioms CodexBCopiasRejilla.origen
#print axioms CodexBCopiasRejilla.intervalo
