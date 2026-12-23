import CodexBComparaDosSitios

/- Codex B · R184. Las palabras de n+1 letras conservan n
   enlaces completos. Se conoce el coste exacto en bits de
   toda la información anterior a la última letra. -/
namespace CodexBPalabrasDeCincoLetras
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras
open CodexBOchoFilas
open CodexBRetornoDeLetras (plazo sitio pareja concreta_de)
open CodexBComparaDosSitios (reduce reduce_una mismo)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x y z n i j : ℕ}
set_option maxHeartbeats 1500000

noncomputable def tiempo (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => largo x+tiempo (U x) n

noncomputable def cuenta (x n : ℕ) := peso (tiempo x n) x
def Dibujo (x y n : ℕ) := ∀ i≤n, lee (U^[i] x)=lee (U^[i] y)

theorem extiende : Dibujo x y (n+1) ↔ lee x=lee y ∧ Dibujo (U x) (U y) n := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),fun i l=>?_⟩
    have t := h (i+1) (by omega)
    rwa [Function.iterate_succ_apply,Function.iterate_succ_apply] at t
  rintro ⟨a,h⟩ (_|i) s
  · exact a
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
  exact h _ (by omega)

theorem recorta (h : Dibujo x y n) (l : i≤n) : Dibujo x y i :=
  fun j u=>h j (u.trans l)

theorem mantiene (p : Sitio x) (n : ℕ) : Sitio (U^[n] x) := by
  induction n with
  | zero => exact p
  | succ n ih => rw [Function.iterate_succ_apply'];exact sitio ih

theorem cotas (x n : ℕ) : n≤tiempo x n ∧ tiempo x n≤4*n := by
  induction n generalizing x with
  | zero => rw [tiempo];omega
  | succ n ih =>
    have := plazo x
    have := ih (U x)
    rw [tiempo];omega

theorem suma (x i j : ℕ) :
    tiempo x (i+j)=tiempo x i+tiempo (U^[i] x) j := by
  induction i generalizing x with
  | zero => rw [zero_add,tiempo,zero_add];rfl
  | succ i ih =>
    rw [Nat.succ_add,tiempo,ih,tiempo,Function.iterate_succ_apply,add_assoc]

theorem avanza (x n : ℕ) : iterar (tiempo x n) x=U^[n] x := by
  induction n generalizing x with
  | zero => rw [tiempo,iterar];rfl
  | succ n ih =>
    rw [tiempo,sumar,Function.iterate_succ_apply]
    exact ih _

theorem pasos (p : Sitio x) (n : ℕ) :
    cuenta x (n+1) = impares x+cuenta (U x) n := by
  rw [cuenta,tiempo,Cota.sumaPeso,(concreta_de p).2.2.2];rfl

theorem observa (p : Sitio x) (q : Sitio y) (h : Dibujo x y (n+1)) :
    fila x=fila y := by
  obtain ⟨e,f⟩ := extiende.mp h
  exact pareja p q (congrArg pos e) (congrArg tipo (f 0 (by omega)))

theorem relojes (p : Sitio x) (q : Sitio y) (h : Dibujo x y n) :
    tiempo x n=tiempo y n ∧ cuenta x n=cuenta y n := by
  induction n generalizing x y with
  | zero => simp only [cuenta,tiempo,peso,and_self]
  | succ n ih =>
    obtain ⟨t,u⟩ := ih (sitio p) (sitio q) (extiende.mp h).2
    rw [tiempo,tiempo,pasos p,pasos q,largo,largo,impares,impares,observa p q h,t,u]
    exact ⟨rfl,rfl⟩

theorem necesario (p : Sitio x) (q : Sitio y) (h : Dibujo x y n) :
    x ≡ y [MOD 9*2^tiempo x n] := by
  induction n generalizing x y with
  | zero =>
    rw [tiempo,pow_zero,mul_one]
    exact (de_sitio p).symm.trans ((congrArg tipo (show lee x=lee y from h 0 le_rfl)).trans
      (de_sitio q))
  | succ n ih =>
    rw [tiempo,reduce p q (observa p q h)]
    exact ih (sitio p) (sitio q) (extiende.mp h).2

theorem suficiente (p : Sitio x) (a : x ≡ y [MOD 9*2^(tiempo x n+3)]) : Dibujo x y n := by
  induction n generalizing x y with
  | zero =>
    rw [tiempo,zero_add] at a
    intro i l
    rw [show i=0 by omega]
    exact mismo a
  | succ n ih =>
    rw [tiempo,add_assoc] at a
    obtain ⟨_,_,b,c⟩ := reduce_una p a
    exact extiende.mpr ⟨b,ih (sitio p) c⟩

theorem uniforme (p : Sitio x) (a : x ≡ y [MOD 9*2^(4*n+3)]) : Dibujo x y n :=
  suficiente p (a.of_dvd (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by have := cotas x n;omega))))

end CodexBPalabrasDeCincoLetras
#print axioms CodexBPalabrasDeCincoLetras.extiende
#print axioms CodexBPalabrasDeCincoLetras.mantiene
#print axioms CodexBPalabrasDeCincoLetras.cotas
#print axioms CodexBPalabrasDeCincoLetras.suma
#print axioms CodexBPalabrasDeCincoLetras.avanza
#print axioms CodexBPalabrasDeCincoLetras.relojes
#print axioms CodexBPalabrasDeCincoLetras.necesario
#print axioms CodexBPalabrasDeCincoLetras.suficiente
#print axioms CodexBPalabrasDeCincoLetras.uniforme
