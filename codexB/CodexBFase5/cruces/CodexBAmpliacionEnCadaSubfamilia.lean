import CodexBElZoomHastaCualquierCorte
import CodexBEscribirTodosLosBits

/- Codex B · R384. Todo mapa finito se amplía en una sola subfamilia de cada subfamilia. Al final del bloque se guarda la letra de origen y el fondo común admite dos orientaciones. -/
namespace CodexBAmpliacionEnCadaSubfamilia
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 2250000

def cabecera (a d u i : ℕ) := if i<d then bits a i else if i=d then u else 1-u

theorem marca (l : 2*d+4≤L) (a : ℕ) (e : u<2) : Marca L d (cabecera a d u) := by
  refine ⟨l,?_⟩
  intro r p _
  unfold cabecera
  split_ifs <;> omega

theorem binaria (a d L : ℕ) (e : u<2) (f : ∀ i, s i<2) (j : ℕ) :
    copia L (cabecera a d u) s j<2 := by
  unfold copia cabecera bits
  split_ifs <;> first | exact f _ | omega

theorem prefijo (l : 2*D b+4≤L) (_p : L≤H) (a u h t : ℕ) :
    Dibuja (alza a b h t) L H (cabecera a (D b) u) s ↔
    Escribe (alza a b h t) (D b) (2*H-D b) (copia L (cabecera a (D b) u) s) := by
  refine ⟨fun g i w=>g _ (by omega),?_⟩
  intro g i w
  by_cases z : i<D b
  · have c : a ≡ alza a b h t [MOD 2^D b] := by rw [alzada];exact conserva ..
    rw [copia,Nat.mod_eq_of_lt (by omega : i<L),ite_eq_right (by omega : i≠L-1),
      cabecera,ite_eq_left z]
    exact (criterio.mpr c i z).symm
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt z)
  exact g _ (by omega)

theorem rama (l : 2*D b+4≤L) (p : L≤H) (a h : ℕ) (e : u<2) (f : ∀ i, s i<2) :
    ∃ z<2^(2*H-D b), ∀ t, Dibuja (alza a b h t) L H (cabecera a (D b) u) s ↔
      t%2^(2*H-D b)=z := by
  obtain ⟨z,t,w⟩ := solo_uno (binaria a (D b) L e f) a b h (2*H-D b)
  exact ⟨z,t,fun i=>(prefijo l p a u h i).trans (w i)⟩

theorem todas (l : 2*D b+4≤L) (p : L≤H) (a h y : ℕ) (e : u<2) :
    ∃ z<2^(2*H-D b), ∀ t, t%2^(2*H-D b)=z →
      ∀ K, L≤K → K≤H →
       (Separa (alza a b h t) K ↔ Separa y (K/L)) ∧
       (Cambio (alza a b h t) K ↔ L∣K ∧ Cambio y (K/L)) ∧
       (∀ I J, Primera (alza a b h t) K I J ↔
         ∃ i j, Primera y (K/L) i j ∧ I = i*L ∧ J=j*L) := by
  obtain ⟨z,v,w⟩ := rama l p a h e (by intro i;unfold bits;omega : ∀ i, bits y i<2)
  refine ⟨z,v,fun t q K a₁ b₁=>?_⟩
  have g := marca l a e
  have r := (w t).mpr q
  exact ⟨limpia g r a₁ b₁,cambios g r a₁ b₁,fun _ _=>viaje g r a₁ b₁⟩

end CodexBAmpliacionEnCadaSubfamilia
#print axioms CodexBAmpliacionEnCadaSubfamilia.marca
#print axioms CodexBAmpliacionEnCadaSubfamilia.binaria
#print axioms CodexBAmpliacionEnCadaSubfamilia.prefijo
#print axioms CodexBAmpliacionEnCadaSubfamilia.rama
#print axioms CodexBAmpliacionEnCadaSubfamilia.todas
