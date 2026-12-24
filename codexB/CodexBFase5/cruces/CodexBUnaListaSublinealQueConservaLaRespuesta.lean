import CodexBElFrenteAgotaLosPisos

/- Codex B · R541. Para 5n bits, como máximo 27^n+29^n destinos conservan la respuesta de todos los positivos menores que 3·32^n. Cada viajero de ese intervalo alcanza la lista a más tardar en 5n+1 pasos. -/
namespace CodexBUnaListaSublinealQueConservaLaRespuesta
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
open CodexBUnaCajaEnCualquierAltura (ajuste)
open CuentaTreinta (muchos cuantos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem separa (n : ℕ) :
    frente (5*n)⊆tabla (3*n) ∪ (muchos n).image (punto (5*n)) := by
  intro y t
  obtain ⟨i,h,rfl⟩ := en_frente.mp t
  apply mem_union.mpr
  by_cases z : peso (5*n) i≤3*n
  · exact Or.inl (pertenece_tabla.mpr ⟨_,z,ubica_punto h⟩)
  rw [ajuste] at h
  exact Or.inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr h,by omega⟩,rfl⟩)

theorem cota (n : ℕ) : #(frente (5*n))≤27^n+29^n := by
  have t := (card_le_card (separa n)).trans (card_union_le _ _)
  have v := t.trans (Nat.add_le_add_left (card_image_le.trans (cuantos n)) _)
  rwa [tamano,pow_mul,show (3:ℕ)^3=27 by decide] at v

theorem reduccion (n : ℕ) :
    ∃ S : Finset ℕ, #S≤27^n+29^n ∧ (∀ y∈S, y%3≠0) ∧
      (∀ x, 0<x → x<3*32^n → ∃ j≤5*n+1, iterar j x∈S) ∧
      ((∀ x, 0<x → x<3*32^n → LlegaA1 x) ↔ ∀ y∈S, LlegaA1 y) := by
  rw [←ajuste]
  exact ⟨_,cota n,fun _ t=>(forma (piso_de t)).2.2,
    fun _ l v=>cubre l v,cubierto _⟩

theorem inferior (g : 6*w≤d) : 3^w≤#(frente d) := by
  simpa only [tamano] using card_le_card (agota g)

theorem cifras (g : 24*(L+1)≤n) : 10^L*#(frente (5*n))<32^n := by
  have q := CodexBNingunaProgresionCabeEnLosCiclos.margen
    (by decide : 3*(0+1)<10^1) g
  have u := cota n
  have t := Nat.pow_le_pow_left (by decide : 27≤29) n
  exact (Nat.mul_le_mul_left _ (by omega : #(frente (5*n))≤3*29^n*(0+1))).trans_lt q

end CodexBUnaListaSublinealQueConservaLaRespuesta
#print axioms CodexBUnaListaSublinealQueConservaLaRespuesta.separa
#print axioms CodexBUnaListaSublinealQueConservaLaRespuesta.cota
#print axioms CodexBUnaListaSublinealQueConservaLaRespuesta.reduccion
#print axioms CodexBUnaListaSublinealQueConservaLaRespuesta.inferior
#print axioms CodexBUnaListaSublinealQueConservaLaRespuesta.cifras
