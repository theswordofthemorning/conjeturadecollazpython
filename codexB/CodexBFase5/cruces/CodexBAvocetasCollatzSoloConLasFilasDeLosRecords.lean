import CodexBAvocetasCuandoElRecordBastaParaElIntervalo

/- Codex B · R1345 · Avocetas. A plazo libre bastan los récords y parejas consecutivas de una franja de ancho lineal. -/
namespace CodexBAvocetasCollatzSoloConLasFilasDeLosRecords
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasLosDosCocientesDeUnaVisita (corta)
open CodexBAvocetasElResponsableTambienEsPregunta (Record)
open CodexBAvocetasElMismoRecordEnTodasLasCopias (principal)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda arbol caracteriza)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence todas no_baja)
open CodexBAvocetasElUmbralDeLasCopiasAltas (necesaria estable)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBElSaldoDeImparesAlLlegarAUno (cita)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaFranjaQueCorrespondeACadaAltura (corte Banda sigue crece adelante atras)
open CodexBAvocetasLaFilaDeUnRecord (Fila Intervalo visita copia transfiere pareja exige)
open CodexBAvocetasCuandoElRecordBastaParaElIntervalo (cubre)

theorem previa (h : Intervalo N) (l : M≤N) : Intervalo M :=
  fun n p v=>h n p (v.trans_le l)

theorem escalon (d : ℕ) :
    Intervalo (corte (d+1)) ↔ Intervalo (corte d) ∧ Fila d :=
  ⟨fun h=>⟨previa h (crece d).le,exige h⟩,fun h=>cubre h.1 h.2⟩

theorem conjunto (d : ℕ) : Intervalo (corte d) ↔ ∀m<d, Fila m := by
  induction d with
  | zero =>
    rw [show corte 0=1 by decide]
    exact ⟨fun _ _ a=>by omega,fun _ n p l=>by omega⟩
  | succ d ih =>
    rw [escalon,ih]
    refine ⟨?_,fun h=>⟨fun m l=>h m (by omega),h _ (by omega)⟩⟩
    rintro ⟨a,b⟩ m l
    rcases (by omega : m<d ∨ m=d) with t|t
    · exact a m t
    rwa [t]

theorem global : Collatz ↔ ∀d,Fila d := by
  constructor
  · exact fun h d=>exige (fun n p _=>h n p)
  intro h n p
  have l : n<corte n :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact (conjunto _).mpr (fun m _=>h m) n p l

end CodexBAvocetasCollatzSoloConLasFilasDeLosRecords
#print axioms CodexBAvocetasCollatzSoloConLasFilasDeLosRecords.previa
#print axioms CodexBAvocetasCollatzSoloConLasFilasDeLosRecords.escalon
#print axioms CodexBAvocetasCollatzSoloConLasFilasDeLosRecords.conjunto
#print axioms CodexBAvocetasCollatzSoloConLasFilasDeLosRecords.global
