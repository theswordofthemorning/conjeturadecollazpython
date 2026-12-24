import CodexBAmpliacionEnCadaSubfamilia
import CodexBCuatroEnUnaFranjaDeCambios

/- Codex B · R385. Para probar la agudeza de la franja se cambia dos veces la fase de una tira de período cuatro. La pareja de marcas separadas por tres señala los cortes. -/
namespace CodexBDosCortesEnLaTiraDeCuatro
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaFaseDeLaCopia (copia Marca fase)
open CodexBCadaBloqueLeeUnaLetra (baja sube divide)
open CodexBAmpliarTodasLasPrimerasParejas (PrimeraEn texto multiplica exacta)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia unica exactamente)
open CodexBElZoomHastaCualquierCorte (Dibuja escala viaje limpia cambios)
open CodexBEscribirTodosLosBits (alzada Escribe solo_uno)
open CodexBCopiaSimultanea (D alza)
open CodexBRamificacionDeUnaFecha (conserva)
open CodexBDosBloquesDeParidad (criterio)
open CodexBAmpliacionEnCadaSubfamilia (cabecera marca rama prefijo)
open CodexBCuatroEnUnaFranjaDeCambios (franja)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 2900000

def tira (n i : ℕ) :=
  if i<n+2 then (if i%4=0 then 1 else 0) else
  if i<2*n+8 then (if i%4=3 then 1 else 0) else
  if i%4=2 then 1 else 0

def Vale (n : ℕ) := 35≤n ∧ n%4=1

theorem binaria (n i : ℕ) : tira n i<2 := by
  unfold tira
  split_ifs <;> decide

theorem marcas (g : Vale n) (i : ℕ) :
    tira n i=1 ∧ tira n (i+3)=1 ↔ i=n-1 ∨ i=2*n+5 := by
  unfold Vale at g
  unfold tira
  constructor
  · intro e
    have u : (i+3)%4=(i%4+3)%4 := (Nat.mod_add_mod ..).symm
    have lim : i%4<4 := Nat.mod_lt i (by decide)
    obtain ⟨a,b⟩ := e
    split_ifs at a b <;> try contradiction
    all_goals
      interval_cases h : i%4 <;> norm_num at u <;> omega
  rintro (rfl|rfl)
  all_goals
    have h : n=4*(n/4)+1 := by omega
    generalize n/4=v at h
    rw [h]
    simp only [show 4*v+1-1=4*v by omega,show 2*(4*v+1)+5=4*(2*v+1)+3 by omega,
      Nat.mul_add_mod,Nat.mul_mod_right,add_assoc]
    split_ifs <;> omega

theorem traslado (g : Vale n) (e : Igual (tira n) i j k)
    (l : i≤t) (h : t+3 < i+k) :
    t=n-1 ∨ t=2*n+5 ↔ j+(t-i)=n-1 ∨ j+(t-i)=2*n+5 := by
  rw [←marcas g,←marcas g]
  have r := e (t-i) (by omega)
  have y := e (t-i+3) (by omega)
  rw [Nat.add_sub_of_le l] at r
  rw [←add_assoc,Nat.add_sub_of_le l,←add_assoc] at y
  rw [r,y]

theorem dentro (g : Vale n) (e : Igual (tira n) i j k)
    (l : i<j) (h : j<n+6) (r : n+2 < i+k) : n ≤ i := by
  have y := g.1
  by_contra! u
  have f := (traslado g e (by omega : i≤n-1) (by omega)).mp (.inl rfl)
  omega

theorem antes (g : Vale n) (e : Igual (tira n) i j k)
    (l : i<j) (h : j<n) (r : n+2<j+k) : False := by
  have y := g.1
  have f := (traslado g (CodexBPrimerasPosicionesDeUnTexto.simetrica e)
    (by omega : j≤n-1) (by omega)).mp (.inl rfl)
  omega

end CodexBDosCortesEnLaTiraDeCuatro
#print axioms CodexBDosCortesEnLaTiraDeCuatro.binaria
#print axioms CodexBDosCortesEnLaTiraDeCuatro.marcas
#print axioms CodexBDosCortesEnLaTiraDeCuatro.traslado
#print axioms CodexBDosCortesEnLaTiraDeCuatro.dentro
#print axioms CodexBDosCortesEnLaTiraDeCuatro.antes
