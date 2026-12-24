import CodexBAvocetasLaFilaDeUnRecord

/- Codex B · R1344 · Avocetas. Una sola fila por récord recupera precisamente la siguiente franja bajo la hipótesis de la anterior. -/
namespace CodexBAvocetasCuandoElRecordBastaParaElIntervalo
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

theorem necesaria (a : 0<n) (h : ¬LlegaA1 n) (v : ∀x<n, 0<x → LlegaA1 x)
    (d : ℕ) : Vence d n := by
  intro k _ x e
  by_contra! g
  have p : 0<x := by
    by_contra! l
    have t : ∀m, iterar m 0=0 := by
      intro m
      induction m with
      | zero => rw [iterar]
      | succ m ih => rw [iterar,show T 0=0 by rw [T]; decide,ih]
    rw [show x=0 by omega,t] at e
    exact (BasesPadres.positivo d n a).ne e
  exact h (transfiere ((shortcut ..).mpr ⟨d,k,e.symm⟩) (v x g p))

theorem cubre (a : Intervalo (corte d)) (r : Fila d) :
    Intervalo (corte (d+1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p l
    by_cases u : n<corte d
    · exact a n p u
    by_cases g : n=1
    · exact (llega_a_1_iff n).mpr (by rw [g];exact identicos_refl 1)
    by_contra t
    have m : ∀x<n, 0<x → LlegaA1 x := fun x b q=>ih x b q (b.trans l)
    have h := necesaria p t m d
    obtain ⟨i,b,c,v,rfl⟩ := atras (by omega) (le_of_not_gt u) l
    have f : Firma d i (peso d i) (iterar d i) := ⟨c,rfl,rfl⟩
    have z := (CodexBAvocetasElUmbralDeLasCopiasAltas.necesaria c (by omega : 0<b+1)
      ((pocos d i).trans (v.2.1.trans (Nat.le_succ _))) h).1
    have s := r _ _ ((principal f).mp z) b v
    have e := identicos_trans (copia f (b+1)) (identicos_trans s (identicos_symm (copia f b)))
    have b0 := v.1
    have b1 : i+2^d*b< i+2^d*(b+1) :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)) _
    exact t (transfiere e (m _ b1 (by positivity)))

end CodexBAvocetasCuandoElRecordBastaParaElIntervalo
#print axioms CodexBAvocetasCuandoElRecordBastaParaElIntervalo.necesaria
#print axioms CodexBAvocetasCuandoElRecordBastaParaElIntervalo.cubre
