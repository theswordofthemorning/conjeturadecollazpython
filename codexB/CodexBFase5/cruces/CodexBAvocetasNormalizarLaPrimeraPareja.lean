import CodexBAvocetasLaConstanteDeUnaPalabra

/- Codex B · R769 · Avocetas. La primera reunión da una progresión de paso impar al separar el múltiplo de la escala del resto pequeño. Se admiten ambos signos de la pendiente. -/
namespace CodexBAvocetasNormalizarLaPrimeraPareja
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasRestosDeUnaRecta (dif resto signo)
open CodexBAvocetasLaRectaDelEncuentro (recta coef positivo rango modulo)
open CodexBAvocetasLaConstanteDeUnaPalabra (cota)
open CodexBAvocetasCuatroEnProgresion (punto)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

structure Normal (n x C p q u h a : ℕ) : Prop where
  chico : h≤3^n
  orden : a≤h
  paso : h=((3:ℤ)^u-2^n).natAbs
  primera : 3^u*punto a h p=2^n*punto a h q
  cerca : -(3:ℤ)^n≤(h:ℤ)*x-C*a ∧ (h:ℤ)*x-C*a≤3^n

variable {n x C p q u : ℕ}

theorem extremos {H A E : ℤ} (f : 0<H) (l : 0<x) (r : x<C) (c : 3^n<C)
    (v : -(3:ℤ)^n≤E ∧ E≤3^n) (e : H*x=C*A+E) : 0≤A ∧ A≤H := by
  have z : (3:ℤ)^n<C := by exact_mod_cast c
  have w : H*((C:ℤ)-x)=(H-A)*C+(-E) := by linear_combination -e
  have a := signo (by omega : -(C:ℤ)<E) (by omega) f (by omega : (0:ℤ)<x)
    (by rw [mul_comm A];exact e : H*x=A*C+E)
  have b := signo (by omega : -(C:ℤ)< -E) (by omega) f (by omega : (0:ℤ)<(C:ℤ)-x) w
  omega

theorem orienta {H A E : ℤ} (f : 0<H) (l : 0<x) (r : x<C) (c : 3^n<C)
    (v : -(3:ℤ)^n≤E ∧ E≤3^n) (e : H*x=C*A+E) (z : H.natAbs=((3:ℤ)^u-2^n).natAbs)
    (b : H.natAbs≤3^n) (y : (3:ℤ)^u*(A+H*p)=2^n*(A+H*q)) :
    Normal n x C p q u H.natAbs A.natAbs := by
  obtain ⟨i,j⟩ := extremos f l r c v e
  have h : (H.natAbs:ℤ)=H := by omega
  have a : (A.natAbs:ℤ)=A := by omega
  refine ⟨b,by omega,z,?_,?_⟩
  · unfold punto
    zify
    rw [abs_of_pos f,abs_of_nonneg i]
    exact y
  rw [h,a,e]
  omega

theorem normal (k : 0<n) (l : 0<x) (r : x<C) (c : 3^n<C)
    (e : iterar n (x+C*p)=x+C*q) :
    ∃ h a, Normal n x C p q (peso n (x+C*p)) h a := by
  let z := x+C*p
  let u := peso n z
  let A := (2:ℤ)^n*q-3^u*p
  let H := dif n z
  let R := resto n z
  have b : H.natAbs≤3^n := (rango k z).2
  have t : H*x=C*A-R := by
    change iterar n z=x+C*q at e
    zify at e
    unfold H dif A R resto u z
    unfold z at e
    push_cast
    linear_combination (2:ℤ)^n*e
  have f : (3:ℤ)^u*(A+H*p)=2^n*(A+H*q) := by
    unfold H dif A u
    ring
  obtain ⟨v,w,_⟩ := cota (le_refl n) z
  change 0≤R at v
  change R≤(3:ℤ)^n at w
  rcases lt_or_gt_of_ne (show H≠0 from positivo k z) with j|j
  · have m : (-H).natAbs=H.natAbs := by omega
    exact ⟨_,_,orienta (H:=-H) (A:=-A) (E:=R) (by omega) l r c (by omega)
      (by linear_combination -t) m (by omega) (by linear_combination -f)⟩
  exact ⟨_,_,orienta (E:=-R) j l r c (by omega) (by rw [←sub_eq_add_neg];exact t)
    rfl b f⟩

end CodexBAvocetasNormalizarLaPrimeraPareja
#print axioms CodexBAvocetasNormalizarLaPrimeraPareja.extremos
#print axioms CodexBAvocetasNormalizarLaPrimeraPareja.orienta
#print axioms CodexBAvocetasNormalizarLaPrimeraPareja.normal
