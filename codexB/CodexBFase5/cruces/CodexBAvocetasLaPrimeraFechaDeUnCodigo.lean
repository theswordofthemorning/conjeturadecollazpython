import CodexBAvocetasDeUnaRachaAUnTableroSinHuecos

/- Codex B · R1045 · Avocetas. La llegada normalizada por dos elevado a la fecha se conserva al añadir un par. Cada código posible tiene una fecha de entrada tras la que permanece en todas las alturas. -/
namespace CodexBAvocetasLaPrimeraFechaDeUnCodigo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasLosDosExtremosDeUnaFirma (par non)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas)
variable {H W L M C : ℕ}
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas anade todas existen)
open CodexBAvocetasLaPruebaFinitaDeUnMargen (Copia Pendientes propaga minimo techo)
open CodexBAvocetasCincoNivelesDeMargen (eleva)
open CodexBAvocetasLaPrimeraRacha (positiva cotas)
open CodexBAvocetasElPeriodoDeLasRachasMinimas (tira multiplica)
open CodexBAvocetasLaTablaDeLasAusencias (coloca)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)

def codigo (d w y : ℕ) := 2^d*y%3^w
def Presente (L w z d : ℕ) := ∃ y, Racha d w y L ∧ codigo d w y=z
def Entra (L w z e : ℕ) := ∀ d, Presente L w z d ↔ e≤d

theorem cancela (p : x<3^w) (q : y<3^w) (h : codigo d w x=codigo d w y) : x=y := by
  have e : 2^d*x≡2^d*y [MOD 3^w] := h
  exact (e.cancel_left_of_coprime (dos_potencias _ _)).eq_of_lt_of_lt p q

theorem lee (v : y<3^w) : Presente L w (codigo d w y) d ↔ Racha d w y L := by
  constructor
  · rintro ⟨x,t,a⟩
    rwa [←cancela (cotas t).1 v a]
  exact fun h=>⟨y,h,rfl⟩

theorem avanza (h : Presente L w z d) (e : d≤n) : Presente L w z n := by
  obtain ⟨y,t,rfl⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  obtain ⟨x,g,p⟩ := tira t k
  refine ⟨x,g,?_⟩
  unfold codigo
  rw [pow_add,mul_assoc]
  exact p.mul_left _

theorem primera (h : Presente L w z d) : ∃ e≤d, Entra L w z e := by
  classical
  have u : ∃ k, Presente L w z k := ⟨d,h⟩
  exact ⟨Nat.find u,Nat.find_min' u h,fun _=>⟨fun t=>Nat.find_min' u t,
    avanza (Nat.find_spec u)⟩⟩

theorem unica (h : Entra L w z d) (g : Entra L w z e) : d=e :=
  le_antisymm ((h e).mp ((g e).mpr le_rfl)) ((g d).mp ((h d).mpr le_rfl))

theorem tarde (h : Entra L w z e) : 0<e := by
  obtain ⟨y,g,_⟩ := (h e).mpr le_rfl
  have p := positiva g
  obtain ⟨i,_,f⟩ := g
  have := ancho (f 0 (by omega))
  omega

end CodexBAvocetasLaPrimeraFechaDeUnCodigo
#print axioms CodexBAvocetasLaPrimeraFechaDeUnCodigo.cancela
#print axioms CodexBAvocetasLaPrimeraFechaDeUnCodigo.lee
#print axioms CodexBAvocetasLaPrimeraFechaDeUnCodigo.avanza
#print axioms CodexBAvocetasLaPrimeraFechaDeUnCodigo.primera
#print axioms CodexBAvocetasLaPrimeraFechaDeUnCodigo.unica
#print axioms CodexBAvocetasLaPrimeraFechaDeUnCodigo.tarde
