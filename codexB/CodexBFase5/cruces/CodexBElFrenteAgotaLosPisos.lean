import CodexBLosPisosDelFrenteTernario

/- Codex B · R540. Los destinos posibles de todas las fechas son exactamente los enteros de notación ternaria que comienzan en dos y terminan en 1 o 2. Ya están los primeros w pisos en fecha 6w. -/
namespace CodexBElFrenteAgotaLosPisos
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem sitio : y∈piso w ↔ 2*3^w≤y ∧ y<3*3^w ∧ y%3≠0 := by
  refine ⟨forma,?_⟩
  rintro ⟨l,h,f⟩
  cases w with
  | zero => simp only [piso,mem_singleton];rw [pow_zero] at l h;omega
  | succ w =>
    apply ubica.mpr
    refine ⟨y-2*3^(w+1),?_,by omega,by omega⟩
    rw [pow_succ] at l ⊢
    omega

theorem ubica_punto (v : i<2^d) : punto d i∈piso (peso d i) := by
  rw [sitio,escribe]
  have h := limite v
  refine ⟨by omega,by omega,?_⟩
  by_cases g : i=0
  · rw [←escribe,g,CodexBTodoViajeroTocaLaUltimaTerceraParte.cero]
    decide
  have u := CodexBUnSufijoBinarioEsUnSufijoTernario.unidad (by omega : 0 < i) v
  cases c : peso d i with
  | zero => rw [c,pow_zero] at h;omega
  | succ k => rw [pow_succ];omega

theorem piso_de (g : y∈frente d) : y∈piso (nivel y) := by
  obtain ⟨i,v,rfl⟩ := en_frente.mp g
  rw [nivel_punto v]
  exact ubica_punto v

theorem hasta (d : ℕ) : frente d⊆tabla d := by
  intro y g
  obtain ⟨i,v,rfl⟩ := en_frente.mp g
  exact pertenece_tabla.mpr ⟨_,CodexBTrazo.cota d i,ubica_punto v⟩

theorem aparece (g : y∈piso w) : y∈frente (6*w) := by
  cases w with
  | zero =>
    have := mem_singleton.mp (show y∈({2} : Finset ℕ) from g)
    subst y
    exact contiene _
  | succ w =>
    obtain ⟨z,u,l,rfl⟩ := ubica.mp g
    obtain ⟨i,_,v,t,h⟩ := CodexBUnSufijoBinarioEsUnSufijoTernario.escribe u l
    exact en_frente.mpr ⟨i,v,by rw [escribe,h,t]⟩

theorem agota (g : 6*w≤d) : tabla w⊆frente d := by
  intro y t
  obtain ⟨k,l,h⟩ := pertenece_tabla.mp t
  exact sube (by omega : 6*k≤d) (aparece h)

theorem exacto (y : ℕ) : (∃ d, y∈frente d) ↔ y∈piso (nivel y) := by
  refine ⟨?_,fun t=>⟨_,aparece t⟩⟩
  rintro ⟨d,t⟩
  exact piso_de t

theorem decision : Collatz ↔ ∀ w, ∀ y∈piso w, LlegaA1 y := by
  rw [CodexBElFrenteConservaCadaClase.total]
  exact ⟨fun h _ _ g=>h _ _ (aparece g),fun h _ _ g=>h _ _ (piso_de g)⟩

end CodexBElFrenteAgotaLosPisos
#print axioms CodexBElFrenteAgotaLosPisos.sitio
#print axioms CodexBElFrenteAgotaLosPisos.ubica_punto
#print axioms CodexBElFrenteAgotaLosPisos.piso_de
#print axioms CodexBElFrenteAgotaLosPisos.hasta
#print axioms CodexBElFrenteAgotaLosPisos.aparece
#print axioms CodexBElFrenteAgotaLosPisos.agota
#print axioms CodexBElFrenteAgotaLosPisos.exacto
#print axioms CodexBElFrenteAgotaLosPisos.decision
