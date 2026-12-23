import CodexBPrimeraTrasLaRacha

/- Codex B · Dos V en el mismo viajero. El contacto elegido
   permite descartar también al de la rama intermedia. -/
namespace CodexBDosVEnUna
open Salidas (iterar T sumar)
open Reinicios (peso)
open CodexBVisita (Primera paso fecha_cero tres)
open CodexBRelojSinCota (vista)
open CodexBPrimeraTrasLaRacha (impar mitad descarta_mitad fecha)
open CodexBProlongaLaAltura (subida)
open CodexBUltimoBrazo (V)
open CodexBCasillasElegidas (Cruce)
open CodexBCincoDescartes (Descarta descarta)
attribute [local irreducible] T iterar peso
variable {j a b y x : ℕ} {L U : ℝ}
set_option maxHeartbeats 1800000

structure Dos (n b y x : ℕ) : Prop where
  pico : 2^n∣y+1
  cuatro : 4∣iterar n y
  primera : Primera y (n+2) ↔ ¬vista y n
  corta : iterar (n+2) y=iterar (n+1) (y/2)
  larga : iterar (n+b) (y/2)=T x
  primero : Descarta y (y/2)
  segundo : Descarta x (y/2)
  inicial : vista x 1
  fijada : 3∣x → Primera x 1

theorem dos (h : Cruce L U j a b y x) (w : peso j y=j) (p : 2/3≤L)
    (l : 0<j+a) (t : 0<b) (o : x%2=1) : Dos (j+a) b y x := by
  obtain ⟨_,z,v⟩ := subida h.sube
  rw [w] at v
  have e := impar v
  have g : 4∣iterar (j+a) y := by
    rw [z]
    have f : 2∣2^b := dvd_pow_self 2 t.ne'
    have m : 2∣V x := by unfold V;omega
    exact Nat.mul_dvd_mul f m
  have m := h.tacha.2.1
  have q := mitad l e g
  have a1 : iterar (j+a+b) (y/2)=T x := by
    obtain ⟨d,r⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
    rw [←h.encuentro,r,show j+a+d.succ=j+a+1+d by omega,
      show j+a+1+d+1=j+a+2+d by omega,sumar (j+a+2),q,sumar (j+a+1)]
  have k : y/2<x := by
    have n := h.inferior
    have h1 := mul_le_mul_of_nonneg_right p (by positivity : (0:ℝ)≤y)
    have u : (y:ℝ)<2*x := by linarith
    have u1 : y<2*x := by exact_mod_cast u
    omega
  have a2 : iterar 1 x = iterar (j+a+b) (y/2) := by rw [a1,iterar,iterar]
  have f : vista x 1 := ⟨y/2,by omega,k,_,a2.symm⟩
  refine ⟨e,g,fecha l e g (h.encima _ (by omega) (by omega)).le (by omega),q,a1,
    (descarta_mitad l e g (by omega)).1,
    descarta (by omega) k ((CodexBIdentidad.shortcut _ _).mpr ⟨1,_,a2⟩),f,?_⟩
  intro d
  refine ⟨f,fun i g' v'=>?_⟩
  rw [show i=0 by omega] at v'
  have u := (fecha_cero (by omega : 0<x)).mp ⟨v',fun _ a'=>by omega⟩
  rw [tres (by omega : x%3=0)] at u
  exact lt_irrefl _ u

end CodexBDosVEnUna
#print axioms CodexBDosVEnUna.dos
