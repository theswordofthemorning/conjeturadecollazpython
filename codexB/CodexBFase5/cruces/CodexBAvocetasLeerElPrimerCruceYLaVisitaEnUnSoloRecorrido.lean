import CodexBAvocetasDeLosDosConjuntosALaPeriodicidadEnDosRelojes

/- Codex B · R1680 · Avocetas. El verificador recorre al mismo tiempo la órbita, el peso y la firmeza de todos los prefijos anteriores a la visita. -/
namespace CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasEmpezarDespuesDelMinimo (Firme)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza decide_pesos)

def Primer (d n : ℕ) := Previa d n ∧ 3^peso d n<2^d
def Corte (d n w y : ℕ) := Primer d n ∧ peso d n=w ∧ iterar d n=y

def mirar (n : ℕ) : ℕ→ℕ × ℕ × Bool
| 0 => (n,0,true)
| j+1 =>
  let v := mirar n j
  (T v.1,v.2.1+v.1%2,v.2.2 && decide (2^j≤3^v.2.1))

theorem previa_mas (d n : ℕ) : Previa (d+1) n ↔ Previa d n ∧ 2^d≤3^peso d n := by
  refine ⟨fun v=>⟨fun i l=>v i (by omega),v d (by omega)⟩,?_⟩
  rintro ⟨a,b⟩ i h
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with l|rfl
  · exact a i l
  exact b

theorem correcto (d n : ℕ) :
    (mirar n d).1=iterar d n ∧ (mirar n d).2.1=peso d n ∧
    ((mirar n d).2.2=true ↔ Previa d n) := by
  induction d with
  | zero => simp [mirar,iterar,peso,Previa]
  | succ d ih =>
    have e : iterar (d+1) n=T (iterar d n) := by rw [sumar];simp [iterar]
    simp only [mirar,ih.1,ih.2.1,ih.2.2,Bool.and_eq_true,decide_eq_true_eq,
      previa_mas,e,partes d n,and_self]

theorem verifica (v : mirar n d=(y,w,true)) : Previa d n ∧ peso d n=w ∧ iterar d n=y := by
  have t := correcto d n
  rw [v] at t
  exact ⟨t.2.2.mp rfl,t.2.1.symm,t.1.symm⟩

theorem primero (v : mirar n d=(y,w,true)) (u : 3^w<2^d) : Corte d n w y := by
  obtain ⟨a,b,c⟩ := verifica v
  exact ⟨⟨a,by rw [b];exact u⟩,b,c⟩

end CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido
#print axioms CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido.previa_mas
#print axioms CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido.correcto
#print axioms CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido.verifica
#print axioms CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido.primero
