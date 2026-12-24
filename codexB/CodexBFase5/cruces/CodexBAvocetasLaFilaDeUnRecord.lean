import CodexBAvocetasLaFranjaQueCorrespondeACadaAltura

/- Codex B · R1343 · Avocetas. Las reuniones entre salidas sucesivas de un récord corresponden a las de cualquier copia de entrada. -/
namespace CodexBAvocetasLaFilaDeUnRecord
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

def Fila (d : ℕ) := ∀w y, Record d w y → ∀b, Banda d b →
    Identicos (y+3^w*(b+1)) (y+3^w*b)

def Intervalo (D : ℕ) := ∀n, 0<n → n<D → LlegaA1 n

theorem visita (n d : ℕ) : Identicos n (iterar d n) :=
  (shortcut ..).mpr ⟨d,0,by rw [iterar]⟩

theorem copia (f : Firma d i w y) (b : ℕ) :
    Identicos (i+2^d*b) (y+3^w*b) := by
  have a := visita (i+2^d*b) d
  rwa [baja f] at a

theorem transfiere (h : Identicos x y) (a : LlegaA1 y) : LlegaA1 x :=
  (llega_a_1_iff _).mpr (identicos_trans h ((llega_a_1_iff _).mp a))

theorem pareja (a : LlegaA1 x) (b : LlegaA1 y) : Identicos x y :=
  identicos_trans ((llega_a_1_iff _).mp a) (identicos_symm ((llega_a_1_iff _).mp b))

theorem exige (a : Intervalo (corte (d+1))) : Fila d := by
  intro w y r b h
  obtain ⟨i,f⟩ := r.1.1
  have l := (adelante f.bajo h).2
  have p := h.1
  have c : i+2^d*b< i+2^d*(b+1) :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)) _
  exact identicos_trans (identicos_symm (copia f (b+1)))
    (identicos_trans (pareja (a _ (by positivity) l) (a _ (by positivity) (c.trans l))) (copia f b))

end CodexBAvocetasLaFilaDeUnRecord
#print axioms CodexBAvocetasLaFilaDeUnRecord.visita
#print axioms CodexBAvocetasLaFilaDeUnRecord.copia
#print axioms CodexBAvocetasLaFilaDeUnRecord.transfiere
#print axioms CodexBAvocetasLaFilaDeUnRecord.pareja
#print axioms CodexBAvocetasLaFilaDeUnRecord.exige
