import LectorEnRuta

/-!
  Aplicación simultánea al lector óptimo de las quince fases y al
  contador de impares, hasta la primera visita por debajo de ℓ^30.
-/
namespace Baile.Ruta
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve Ritmo Auditoria Salidas
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y z h H : ℕ} {ε u v : ℝ} {S : Finset ℕ}

open Camaleonas (tramos R bits)

theorem tramos_suma (x a n : ℕ) :
    tramos (a+n) x ≤ tramos a x + tramos n (advance x a) ∧
      tramos a x + tramos n (advance x a) ≤ tramos (a+n) x + 1 := by
  rw [RelojesLibres.recorrido,tramos,Camaleonas.separar]
  refine ⟨(Camaleonas.juntar_palabras ..).2,?_⟩
  change Camaleonas.coste 0 _ + Camaleonas.coste 0 _ ≤ Camaleonas.coste 0 _ + 1
  rw [(Camaleonas.anexar ..).1,add_assoc]
  exact Nat.add_le_add_left (Camaleonas.compara _ _ _).1 _

def cambios : Lector where
  cuenta x n := tramos n x
  media := mediaC
  min := by rw [tasaC.1];norm_num
  max := by rw [tasaC.1];norm_num
  cota x n := by have := Camaleonas.pendiente n x;omega
  suma := tramos_suma

def paridades : Lector where
  cuenta := oddCount
  media := 1/2
  min := by norm_num
  max := by norm_num
  cota := count_le
  suma x a n := by rw [joint];omega

theorem cuenta_cambios : cambios.medida.Ensayo 2 :=
  cambios.pase lector 0 (fun n x => ⟨(saldoC n x).1,(saldoC n x).2.le⟩)

theorem cuenta_impar : paridades.medida.Ensayo 2 := by
  apply paridades.pase impares ()
  intro n x
  change impares.saldo () n x ≤ (oddCount x n:ℝ)-n*(1/2) ∧
    (oddCount x n:ℝ)-n*(1/2) ≤ impares.saldo () n x+1
  rw [peso,RelojesLibres.impares]
  constructor <;> linarith

def Medido (x : ℕ) := cambios.medida.Normal x ∧ paridades.medida.Normal x

theorem medidos : Summable (costeQ (fun x => ¬Medido x)) := by
  simpa only [Medido,Medida.fallaM,not_and_or] using
    Fibras.serie_union cuenta_cambios.serie cuenta_impar.serie

def EnCurso (x j : ℕ) := ∀ i, i < j → (rango x)^30 ≤ iterar i x

def ancho (x n : ℕ) := 65536*radio (rango (rango x)) n

theorem Medido.lee (hx : Medido x) (he : EnCurso x (a+n)) :
    |(tramos n (iterar a x):ℝ)-n*mediaC| ≤ ancho x n ∧
      |(Reinicios.peso n (iterar a x):ℝ)-n/2| ≤ ancho x n := by
  have hs (i) (hi : i < a+n) : (rango x)^30≤advance x i := by
    rw [RelojesLibres.recorrido]
    exact he i hi
  have hm := cambios.aplica hx.1 hs
  have hp := paridades.aplica hx.2 hs
  rw [RelojesLibres.recorrido] at hm hp
  change |(oddCount (iterar a x) n:ℝ)-n*(1/2)| ≤ _ at hp
  rw [RelojesLibres.impares,mul_one_div] at hp
  exact ⟨hm,hp⟩

#print axioms tramos_suma
#print axioms cuenta_cambios
#print axioms cuenta_impar
#print axioms medidos
#print axioms Medido.lee
end
end Baile.Ruta
