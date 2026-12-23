import CodexBProductoSinRepetir

/- Codex B · R175. Si dos cortes no regresan al origen,
   al menos una de las dos fracciones tiene que ser costosa.
   La separación h se mide en pasos reales de T. -/
namespace CodexBDosCortesSinRetorno
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBDenominadorDelDibujo (den distintos margen limite)
open CodexBDosSignosParaElCentro (techo)
open Finset (range)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x i h A C D F M R S : ℕ}
set_option maxHeartbeats 1450000

theorem triangulo (a b c : ℕ) : Nat.dist a c≤Nat.dist a b+Nat.dist b c := by
  unfold Nat.dist
  omega

theorem menor (a b : ℕ) : Nat.dist a b≤max a b := by
  unfold Nat.dist
  omega

theorem separa (r : Nat.dist A C≤R*M) (s : Nat.dist (A*D) (C*F)≤S*(D*M)) :
    C*Nat.dist D F ≤ D*(R+S)*M := by
  have a := triangulo (C*D) (A*D) (C*F)
  rw [Nat.dist_mul_left,Nat.dist_mul_right,Nat.dist_comm C A] at a
  calc
    _ ≤ _ := a
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ r) s
    _ = _ := by ring

theorem dos (f : D≠F) (r : Nat.dist A C≤R*M) (s : Nat.dist (A*D) (C*F)≤S*(D*M)) :
    max A C ≤ (D+1)*(R+S)*M := by
  have u : C≤D*(R+S)*M := le_trans (Nat.le_mul_of_pos_right _ (Nat.dist_pos_of_ne f))
    (separa r s)
  have t : Nat.dist A C≤(R+S)*M := r.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  rw [add_mul,one_mul,add_mul]
  unfold Nat.dist at t
  omega

theorem dos_fechas (l : 0<h) (a : iterar i x≠x) (b : iterar (i+h) x≠x) :
    max (2^i) (3^peso i x) ≤ (2^h+1)*(den i x+den (i+h) x)*max x (iterar i x) := by
  have r := (limite a).trans (Nat.mul_le_mul_left _ (menor _ _))
  have u : max x (iterar (i+h) x) ≤ 2^h*max x (iterar i x) := by
    rw [sumar]
    exact max_le ((le_max_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      ((techo _ h).trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
  have s := (limite b).trans (Nat.mul_le_mul_left _ ((menor _ _).trans u))
  rw [margen,pow_add,Cota.sumaPeso,pow_add] at s
  exact dos (distintos l _) r s

theorem quita {Y K : ℕ} (c : 0<C) (xm : x≤K) (t : A*Y≤C*K)
    (l : max A C ≤ R*max x Y) : A≤R*K := by
  rcases le_total Y x with v|v
  · rw [max_eq_left v] at l
    exact ((le_max_left _ _).trans l).trans (Nat.mul_le_mul_left _ xm)
  rw [max_eq_right v] at l
  apply Nat.le_of_mul_le_mul_right _ c
  calc
    A*C ≤ A*(R*Y) := Nat.mul_le_mul_left _ ((le_max_right _ _).trans l)
    _ = R*(A*Y) := by ring
    _ ≤ R*(C*K) := Nat.mul_le_mul_left _ t
    _ = _ := by ring

theorem barrera (p : 0<x) (l : 0<h) (a : iterar i x≠x) (b : iterar (i+h) x≠x)
    (f : Set.InjOn (fun j=>iterar j x) ↑(range i)) :
    2^i ≤ (2^h+1)*(den i x+den (i+h) x)*((i+1)*x) :=
  quita (by positivity) (Nat.le_mul_of_pos_left _ (by omega))
    (CodexBProductoSinRepetir.cota p f) (dos_fechas l a b)

end CodexBDosCortesSinRetorno
#print axioms CodexBDosCortesSinRetorno.triangulo
#print axioms CodexBDosCortesSinRetorno.menor
#print axioms CodexBDosCortesSinRetorno.separa
#print axioms CodexBDosCortesSinRetorno.dos
#print axioms CodexBDosCortesSinRetorno.dos_fechas
#print axioms CodexBDosCortesSinRetorno.quita
#print axioms CodexBDosCortesSinRetorno.barrera
