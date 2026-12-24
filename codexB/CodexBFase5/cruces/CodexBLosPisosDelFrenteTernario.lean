import CodexBElDestinoAltoRecuerdaAlBajo

/- Codex B · R539. El piso w reúne todos los destinos con primer trito dos, w tritos adicionales y último trito distinto de cero. Hasta el piso w incluido hay exactamente tres elevado a w posiciones. -/
namespace CodexBLosPisosDelFrenteTernario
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def celda (k i : ℕ) := 2*3^(k+1)+3*(i/2)+(i%2+1)
def piso : ℕ → Finset ℕ
  | 0 => {2}
  | k+1 => (range (2*3^k)).image (celda k)
def tabla : ℕ → Finset ℕ
  | 0 => {2}
  | k+1 => tabla k ∪ piso (k+1)

theorem posiciones (k : ℕ) : #(piso (k+1))=2*3^k := by
  have v : Function.Injective (celda k) := by
    intro i j t
    unfold celda at t
    omega
  rw [piso,card_image_of_injective _ v,card_range]

theorem ubica : y∈piso (k+1) ↔ ∃ z, z%3≠0 ∧ z<3^(k+1) ∧ 2*3^(k+1)+z=y := by
  rw [piso,mem_image]
  constructor
  · rintro ⟨i,t,rfl⟩
    have h := mem_range.mp t
    refine ⟨3*(i/2)+(i%2+1),by omega,by rw [pow_succ];omega,?_⟩
    unfold celda
    omega
  rintro ⟨z,h,l,rfl⟩
  rw [pow_succ] at l
  refine ⟨2*(z/3)+(z%3-1),mem_range.mpr (by omega),?_⟩
  unfold celda
  omega

theorem forma (g : y∈piso w) :
    2*3^w≤y ∧ y<3*3^w ∧ y%3≠0 := by
  cases w with
  | zero => simp only [piso,mem_singleton] at g;subst y;decide
  | succ w =>
    obtain ⟨z,u,l,rfl⟩ := ubica.mp g
    rw [pow_succ] at l ⊢
    omega

theorem altura (g : y∈piso w) : nivel y=w := by
  obtain ⟨l,t,_⟩ := forma g
  unfold nivel
  have p : 0<3^w := by positivity
  apply (Nat.log_eq_iff (.inr ⟨by decide,by omega⟩)).mpr
  rw [pow_succ]
  omega

theorem pertenece_tabla : y∈tabla w ↔ ∃ k≤w, y∈piso k := by
  induction w with
  | zero => simp [tabla,piso]
  | succ w ih =>
    rw [tabla,mem_union,ih]
    constructor
    · rintro (⟨k,t,l⟩|v)
      · exact ⟨k,by omega,l⟩
      exact ⟨_,le_rfl,v⟩
    rintro ⟨k,t,l⟩
    rcases lt_or_eq_of_le t with g|rfl
    · exact Or.inl ⟨k,by omega,l⟩
    exact Or.inr l

theorem tamano (w : ℕ) : #(tabla w)=3^w := by
  induction w with
  | zero => simp [tabla]
  | succ w ih =>
    have u : Disjoint (tabla w) (piso (w+1)) := by
      rw [disjoint_left]
      intro x a b
      obtain ⟨k,t,h⟩ := pertenece_tabla.mp a
      have := (altura h).symm.trans (altura b)
      omega
    rw [tabla,card_union_of_disjoint u,ih,posiciones,pow_succ]
    omega

end CodexBLosPisosDelFrenteTernario
#print axioms CodexBLosPisosDelFrenteTernario.posiciones
#print axioms CodexBLosPisosDelFrenteTernario.ubica
#print axioms CodexBLosPisosDelFrenteTernario.forma
#print axioms CodexBLosPisosDelFrenteTernario.altura
#print axioms CodexBLosPisosDelFrenteTernario.pertenece_tabla
#print axioms CodexBLosPisosDelFrenteTernario.tamano
