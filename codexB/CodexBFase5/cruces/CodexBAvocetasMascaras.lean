import CodexBAvocetasRelojCircular

/- Codex B · R660 · Avocetas. Para todo sufijo que haya entrado en cualquier ciclo positivo, la máscara completa de éxitos y excepciones se repite desde un corte calculable. -/
namespace CodexBAvocetasMascaras
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBPesoDeUnaOrbitaAcotada (Acotada)
open CodexBAvocetasContraccion (radio)
open CodexBAvocetasUltimos (rama)
open CodexBAvocetasUmbral (inicio finito)
open CodexBAvocetasRelojCircular
open CodexBAvocetasCertificado (toca lectura)
open CodexBAvocetasCorte (sube)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

structure Ciclo (x h s M : ℕ) : Prop where
  positivo : 0<x
  longitud : 0<s
  cierra : iterar s (iterar h x)=iterar h x
  maximo : ∀ i<h+s, iterar i x≤M

def desde (M P e h : ℕ) := max h (inicio M P e)+radio M P e
def mascara (x d e p q : ℕ) := toca (d+e) (rama x d p) (rama x d q)

variable {x h s M P e d p q : ℕ}

theorem certificado (p : 0<x) (v : 0<s) (l : iterar s (iterar h x)=iterar h x) :
    Ciclo x h s (2^(h+s)*x) :=
  ⟨p,v,l,fun i r=>(sube ..).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) r.le))⟩

theorem acotada (g : Ciclo x h s M) : Acotada x M := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases l : i<h+s
    · exact g.maximo i l
    have v := g.longitud
    have a := rota g.cierra (show h≤ i-s by omega)
    rw [←sumar,Nat.sub_add_cancel (by omega)] at a
    exact a.le.trans (ih (i-s) (by omega))

theorem identica (g : Ciclo x h s M) (u : p≤P) (v : q≤P)
    (b : desde M P e h≤d) :
    mascara x (d+vueltas e*s) e p q=mascara x d e p q := by
  unfold desde at b
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show radio M P e≤d by omega)
  rw [Nat.add_comm (radio M P e) j,add_right_comm j (radio M P e)]
  apply Bool.eq_iff_iff.mpr
  have t := acotada g
  have a := circulo g.cierra (show h≤j by omega) e
  simp only [Estado,Prod.mk.injEq] at a
  rw [mascara,mascara,lectura,lectura,
    finito g.positivo t u v (by omega),finito g.positivo t u v (by omega),a.1,a.2]

theorem varias (g : Ciclo x h s M) (u : p≤P) (v : q≤P) (b : desde M P e h≤d) (n : ℕ) :
    mascara x (d+n*(vueltas e*s)) e p q=mascara x d e p q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,←add_assoc,identica g u v (by omega),ih]

end CodexBAvocetasMascaras
#print axioms CodexBAvocetasMascaras.certificado
#print axioms CodexBAvocetasMascaras.acotada
#print axioms CodexBAvocetasMascaras.identica
#print axioms CodexBAvocetasMascaras.varias
