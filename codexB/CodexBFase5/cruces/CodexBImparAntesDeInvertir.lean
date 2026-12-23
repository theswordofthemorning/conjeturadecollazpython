import CodexBBrechaDelMapa

/- Codex B · Para que una arista de 45 invierta el orden hay
   un impar menor que 640 en la rama que parte del menor.
   Se permiten orígenes iguales para detectar regresos. -/
namespace CodexBImparAntesDeInvertir
open Salidas (iterar sumar T)
open Reinicios (peso)
open CodexBLogaritmosDelMapa (dos tres)
open CodexBCosteDelUno (impar angulo altura)
open Real
attribute [local irreducible] T iterar peso
variable {a b i j p q : ℕ}
set_option maxHeartbeats 3000000

theorem hueco (s : i≤45) (t : j≤45) (c : p ≤ i)
    (f : angulo j q < angulo i p) :
    (p:ℝ)<3*640*(angulo i p-angulo j q) := by
  obtain ⟨u,v,g,_,e⟩ := CodexBBrechaDelMapa.base (A:=65) (P:=41) (B:=19) (Q:=12)
    (by decide) i j p q 640
  have U : (21:ℝ)<3*640*angulo 65 41 := by
    unfold angulo;push_cast;linarith only [dos.1,dos.2,tres.1,tres.2]
  have V : (26:ℝ)< -(3*640*angulo 19 12) := by
    unfold angulo;push_cast;linarith only [dos.1,dos.2,tres.1,tres.2]
  push_cast at g e
  have h : 0<3*640*(angulo i p-angulo j q) :=
    mul_pos (by norm_num) (sub_pos.mpr f)
  rw [e] at h ⊢
  have A : 0<u ∨ v<0 := by
    by_contra! l
    have r := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast l.1 : (u:ℝ)≤0)
      (by linarith only [U] : (0:ℝ)≤3*640*angulo 65 41)
    have w := mul_nonneg (by exact_mod_cast l.2 : (0:ℝ)≤v)
      (by linarith only [V] : (0:ℝ)≤ -(3*640*angulo 19 12))
    linarith only [h,r,w]
  have C : v≤-1 := by omega
  have H := mul_le_mul_of_nonneg_right (by exact_mod_cast C : (v:ℝ)≤-1)
    (by linarith only [V] : (0:ℝ)≤ -(3*640*angulo 19 12))
  by_cases l : u=0
  · subst u
    have r : (p:ℝ)≤26 := by exact_mod_cast (show p≤26 by omega)
    push_cast
    linarith only [V,H,r]
  have R := mul_le_mul_of_nonneg_right
    (show (1:ℝ)≤u by exact_mod_cast (show 1≤u by omega))
    (by linarith only [U] : (0:ℝ)≤3*640*angulo 65 41)
  have r : (p:ℝ)≤45 := by exact_mod_cast c.trans s
  linarith only [V,U,H,R,r]

theorem coste (z : 0<a) (s : ∀ k < i, iterar k a%2=1 → 640 ≤ iterar k a) :
    altura i a ≤ log a-log (iterar i a)+(peso i a:ℝ)/(3*640) := by
  induction i generalizing a with
  | zero => simp [altura,angulo,iterar,peso]
  | succ i h =>
    have t : 0<T a := by rw [T];split <;> omega
    have b := h t (by
      intro k l f
      have g := s (k+1) (by omega)
      rw [iterar] at g
      exact g f)
    have q : angulo 1 (a%2) ≤ log a-log (T a)+(↑(a%2):ℝ)/(3*640) := by
      rcases Nat.mod_two_eq_zero_or_one a with e|e
      · have u := (CodexBCosteDelUno.paso (by decide : 0<1) z).2
        rw [e] at u ⊢
        simpa using u
      have u := s 0 (by omega)
      rw [iterar] at u
      exact_mod_cast (CodexBCosteDelUno.paso (by decide : 0<640) (u e)).2
    have f : altura (i+1) a = angulo 1 (a%2)+altura i (T a) := by
      unfold altura angulo
      rw [peso];push_cast;ring
    rw [f,iterar,peso,Nat.cast_add,add_div]
    linarith only [q,b]

theorem inferior (z : 0<b) (j : ℕ) :
    log b-log (iterar j b) ≤ altura j b := by
  have s : CodexBCosteDelUno.Suelo 1 b := by
    intro y i j e
    exact CodexBSeisElevado.positiva z e
  exact (CodexBCosteDelUno.coste (by decide : 0<1) s j).1

theorem angulos (h : 2^j*3^p<2^i*3^q) : angulo j q < angulo i p := by
  have q₁ := log_lt_log (by positivity : (0:ℝ)<2^j*3^p)
    (by exact_mod_cast h : (2:ℝ)^j*3^p<2^i*3^q)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at q₁
  unfold angulo
  linarith only [q₁]

theorem corta (z : 0<a) (g : a≤b) (s : i≤45) (t : j≤45)
    (q : iterar i a = iterar j b) (f : 2^j*3^peso i a<2^i*3^peso j b) :
    ∃ k < i, iterar k a%2=1 ∧ iterar k a<640 := by
  by_contra! v
  have e := hueco s t (Cota.tope i a) (angulos f)
  have h := coste z v
  have p := inferior (lt_of_lt_of_le z g) j
  have b₁ := log_le_log (by positivity : (0:ℝ)<a) (by exact_mod_cast g : (a:ℝ)≤b)
  rw [q] at h
  unfold altura at h p
  linarith only [h,p,e,b₁]

end CodexBImparAntesDeInvertir
#print axioms CodexBImparAntesDeInvertir.hueco
#print axioms CodexBImparAntesDeInvertir.coste
#print axioms CodexBImparAntesDeInvertir.angulos
#print axioms CodexBImparAntesDeInvertir.corta
