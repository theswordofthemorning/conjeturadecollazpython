import CodexBAvocetasLaUltimaRamaNoPuedeBajar

/- Codex B · R1183 · Avocetas. Para decidir si una firma aparece por primera vez sólo hay que mirar el piso anterior. Todos sus índices de estreno son impares. -/
namespace CodexBAvocetasLasFirmasNuevasQueResisten
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasUnBordeNoTieneVecina (recorta)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (positivo)
open CodexBAvocetasLaAlturaDeUnSoloRepresentante (Origen desde)
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel)
open CodexBAvocetasTresMarcasArrastranLaCuarta (Prueba Crece Tres)
open CodexBAvocetasSeDuplicaLaFranja (Tramo)
open CodexBAvocetasLaInduccionPorAlturas (Pares dobla)
open CodexBAvocetasOchentaPasosParaLaBase (Final creciente pares inicial a_uno contacto sigue)
open CodexBAvocetasCadaRamaAltaTieneCompania (Una avanza cambia)
open CodexBAvocetasUnSoloRepartoEnLaMismaAltura (cita)
open CodexBAvocetasUnaParejaEnLugarDeDos (Superior reloj arriba)
open CodexBAvocetasTransportarLosCuatroRelojes (traslada)
open CodexBAvocetasTrasladarLaParejaAlta (Alta columna mueve ligera baja)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasDecision (tablero)
open IgualdadIdentitaria (Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste orden techo pesado fuerte)

def Nueva (d w y : ℕ) :=
  (∃i, Firma d i w y) ∧ (d=0 ∨ ¬∃j, Firma (d-1) j w y)

def Dificil (d w y : ℕ) :=
  0<w ∧ Nueva d w y ∧ ∀i, Firma d i w y → Resiste d i

def Salida (w y q : ℕ) := Cita q (y+3^w*2) (y+3^w*3)

def Lista (d q : ℕ) := ∀m≤d, ∀w y, Dificil m w y → Salida w y q

theorem estreno (d w y : ℕ) : Nueva d w y ↔ Origen w y d := by
  constructor
  · rintro ⟨⟨i,f⟩,h⟩
    obtain ⟨m,l,t⟩ := desde f
    have a : d=m := by
      by_contra! v
      exact (h.resolve_left (by omega)) ((t _).mpr (by omega : m≤d-1))
    rwa [a]
  intro f
  refine ⟨(f d).mpr le_rfl,?_⟩
  by_cases r : d=0
  · exact Or.inl r
  exact Or.inr (fun l=>by have := (f _).mp l;omega)

theorem positiva (f : Firma d i w y) (v : 0<w) : 0 < i := by
  by_contra! l
  have s := f.cuenta
  rw [show i=0 by omega,(CodexBAvocetasLasSieteFirmas.ceros d).cuenta] at s
  omega

theorem primera_impar (h : Nueva d w y) (v : 0<w) (f : Firma d i w y) :
    i%2=1 := by
  have l := positiva f v
  have a := f.bajo
  cases d with
  | zero => rw [pow_zero] at a;omega
  | succ d =>
    by_contra! r
    obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : i%2=0)
    exact (h.2.resolve_left (by omega)) ⟨j,recorta f⟩

theorem testigo (h : Dificil d w y) :
    ∃i, Firma d i w y ∧ i%2=1 ∧ Resiste d i ∧ 2^d<4*3^w := by
  obtain ⟨i,f⟩ := h.2.1.1
  have v := h.2.2 i f
  exact ⟨i,f,primera_impar h.2.1 h.1 f,v,fuerte f v⟩

theorem anteriores (h : Lista d q) (l : n≤d) : Lista n q :=
  fun _ v=>h _ (v.trans l)

end CodexBAvocetasLasFirmasNuevasQueResisten
#print axioms CodexBAvocetasLasFirmasNuevasQueResisten.estreno
#print axioms CodexBAvocetasLasFirmasNuevasQueResisten.positiva
#print axioms CodexBAvocetasLasFirmasNuevasQueResisten.primera_impar
#print axioms CodexBAvocetasLasFirmasNuevasQueResisten.testigo
#print axioms CodexBAvocetasLasFirmasNuevasQueResisten.anteriores
