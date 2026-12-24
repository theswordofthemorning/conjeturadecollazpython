import CodexBAvocetasElUmbralDeLasCopiasAltas

/- Codex B · R1342 · Avocetas. Cada natural mayor que uno tiene una posición inequívoca entre dos múltiplos consecutivos de potencias de dos. -/
namespace CodexBAvocetasLaFranjaQueCorrespondeACadaAltura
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

def corte (d : ℕ) := 2^d*(d+1)
def Banda (d b : ℕ) := 0<b ∧ d≤b ∧ b≤2*d+2

theorem sigue (d : ℕ) : corte (d+1)=2^d*(2*d+4) := by
  rw [corte,pow_succ,mul_assoc]
  ring

theorem crece (d : ℕ) : corte d<corte (d+1) := by
  rw [sigue,corte]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

theorem adelante (a : i<2^d) (l : Banda d b) :
    corte d≤ i+2^d*(b+1) ∧ i+2^d*(b+1)<corte (d+1) := by
  obtain ⟨_,h,t⟩ := l
  have v := Nat.mul_le_mul_left (2^d) (by omega : d+1≤b+1)
  have r := Nat.mul_le_mul_left (2^d) (by omega : b+1+1≤2*d+4)
  rw [Nat.mul_succ] at r
  rw [sigue,corte]
  omega

theorem atras (p : 1<n) (l : corte d≤n) (h : n<corte (d+1)) :
    ∃i b, i<2^d ∧ Banda d b ∧ n=i+2^d*(b+1) := by
  have t : 0<2^d := by positivity
  rw [sigue,mul_comm] at h
  rw [corte,mul_comm] at l
  have v := (Nat.le_div_iff_mul_le t).mpr l
  have a := (Nat.div_lt_iff_lt_mul t).mpr h
  have g : 1<n/2^d := by
    by_cases e : d=0
    · simpa only [e,pow_zero,Nat.div_one] using p
    omega
  refine ⟨n%2^d,n/2^d-1,Nat.mod_lt n t,⟨by omega,by omega,by omega⟩,?_⟩
  rw [Nat.sub_add_cancel g.le,Nat.mod_add_div]

theorem unico (a : corte d≤n) (b : n<corte (d+1))
    (g : corte m≤n) (h : n<corte (m+1)) : d=m := by
  have v : Monotone corte := monotone_nat_of_le_succ (fun j=>(crece j).le)
  rcases lt_trichotomy d m with t|t|t
  · exact absurd (v (by omega : d+1≤m)) (by omega)
  · exact t
  exact absurd (v (by omega : m+1≤d)) (by omega)

end CodexBAvocetasLaFranjaQueCorrespondeACadaAltura
#print axioms CodexBAvocetasLaFranjaQueCorrespondeACadaAltura.sigue
#print axioms CodexBAvocetasLaFranjaQueCorrespondeACadaAltura.crece
#print axioms CodexBAvocetasLaFranjaQueCorrespondeACadaAltura.adelante
#print axioms CodexBAvocetasLaFranjaQueCorrespondeACadaAltura.atras
#print axioms CodexBAvocetasLaFranjaQueCorrespondeACadaAltura.unico
