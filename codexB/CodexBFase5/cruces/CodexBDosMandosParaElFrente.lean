import CodexBUnaListaSublinealQueConservaLaRespuesta

/- Codex B · R542. Los destinos de la siguiente fecha se obtienen sólo con los destinos presentes. Cada uno produce dos salidas, una en su piso y otra en el siguiente. -/
namespace CodexBDosMandosParaElFrente
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBAgregarUnCeroTrasElPrimerUno (Falla Marca Primera Paso)
open CodexBUnaSolaExcepcionEnElCorte (Cubierto)
open CodexBTodoViajeroTocaLaUltimaTerceraParte (cabecera punto frente pertenece en_frente extremo contiene crece sube cubre)
open CodexBElFrenteConservaCadaClase (representa cubierto)
open CodexBElDestinoAltoRecuerdaAlBajo (nivel escala bajo escribe limite nivel_punto base pareja comprime)
open CodexBLosPisosDelFrenteTernario (celda piso tabla posiciones ubica forma altura pertenece_tabla tamano)
open CodexBElFrenteAgotaLosPisos (sitio ubica_punto piso_de hasta aparece agota)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def boton (b y : ℕ) := T (y+(2+b)*escala y)
def gira (y : ℕ) := if y%2=0 then boton 0 y else boton 1 y
def sube_piso (y : ℕ) := if y%2=0 then boton 1 y else boton 0 y

theorem paso_frente (h : i<2^d) (b : ℕ) :
    punto (d+1) (i+2^d*b)=boton b (punto d i) := by
  have u : cabecera (d+1) (i+2^d*b) = i+2^d*(4+b) := by unfold cabecera;ring
  unfold boton
  rw [base h,escribe d i]
  change iterar (d+1) (cabecera (d+1) _)=_
  rw [paso,u,(alzar d i (4+b)).1]
  congr 1
  ring

theorem botones (d : ℕ) :
    frente (d+1)=((frente d).image (boton 0)) ∪ ((frente d).image (boton 1)) := by
  ext y
  rw [en_frente,mem_union,mem_image,mem_image]
  constructor
  · rintro ⟨i,v,rfl⟩
    rw [pow_succ] at v
    by_cases h : i<2^d
    · left
      exact ⟨_,pertenece h,by simpa only [mul_zero,add_zero] using (paso_frente h 0).symm⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have c : j<2^d := by omega
    right
    exact ⟨_,pertenece c,by simpa only [mul_one,add_comm j] using (paso_frente c 1).symm⟩
  rintro (⟨z,t,rfl⟩|⟨z,t,rfl⟩)
  · obtain ⟨i,g,rfl⟩ := en_frente.mp t
    exact ⟨_,by rw [pow_succ,mul_zero];omega,paso_frente g 0⟩
  obtain ⟨i,g,rfl⟩ := en_frente.mp t
  exact ⟨_,by rw [pow_succ,mul_one];omega,paso_frente g 1⟩

theorem creacion (d : ℕ) :
    frente (d+1)=(frente d).image gira ∪ (frente d).image sube_piso := by
  ext y
  rw [botones,mem_union,mem_union,mem_image,mem_image,mem_image,mem_image]
  constructor
  · rintro (⟨z,h,rfl⟩|⟨z,h,rfl⟩)
    · by_cases t : z%2=0
      · exact Or.inl ⟨z,h,by rw [gira,ite_eq_left t]⟩
      exact Or.inr ⟨z,h,by rw [sube_piso,ite_eq_right t]⟩
    by_cases t : z%2=0
    · exact Or.inr ⟨z,h,by rw [sube_piso,ite_eq_left t]⟩
    exact Or.inl ⟨z,h,by rw [gira,ite_eq_right t]⟩
  rintro (⟨z,h,rfl⟩|⟨z,h,rfl⟩)
  · unfold gira
    split_ifs
    · exact Or.inl ⟨z,h,rfl⟩
    exact Or.inr ⟨z,h,rfl⟩
  unfold sube_piso
  split_ifs
  · exact Or.inr ⟨z,h,rfl⟩
  exact Or.inl ⟨z,h,rfl⟩

theorem ambas (h : x∈frente d) : gira x∈frente (d+1) ∧ sube_piso x∈frente (d+1) := by
  rw [creacion]
  exact ⟨mem_union_left _ (mem_image_of_mem _ h),mem_union_right _ (mem_image_of_mem _ h)⟩

end CodexBDosMandosParaElFrente
#print axioms CodexBDosMandosParaElFrente.paso_frente
#print axioms CodexBDosMandosParaElFrente.botones
#print axioms CodexBDosMandosParaElFrente.creacion
#print axioms CodexBDosMandosParaElFrente.ambas
