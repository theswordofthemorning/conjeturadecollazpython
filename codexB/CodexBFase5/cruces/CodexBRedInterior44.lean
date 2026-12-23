import CodexBDosExpansiones
import CodexBSinRadioDeEncuentro

/- Codex B · Para estudiar el tamaño por dentro se conservan
   sólo las fechas de la 16 a la 44 de cada viajero. -/
namespace CodexBRedInterior44
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero unica)
open CodexBExpansionLocal (bueno sirve)
open CodexBRedConRelevos (grupo compara lleva)
open CodexBUmbralDeVentanas (despues)
open CodexBSinRadioDeEncuentro (razon)
open Finset
open scoped Classical
attribute [local irreducible] T iterar QuinceMenos.pendientes

def tramo (_ i : ℕ) := 16≤ i ∧ i≤44
def origenes (s : Finset ℕ) := ∀ x∈s, viajero x
def puntos (s : Finset ℕ) (k : ℕ) :=
  (s ×ˢ range k).image (fun t=>iterar (16+t.2) t.1)
def muestra (s : Finset ℕ) := puntos s 29
noncomputable def cerca (s : Finset ℕ) :=
  (range (2^88*s.sup id+1)).filter (fun y=>∃ x∈s, compara tramo x y)

variable {x y z i k : ℕ} {s r : Finset ℕ}

theorem posicion : z∈puntos s k ↔ ∃ w∈s, ∃ j<k, iterar (16+j) w=z := by
  simp only [puntos,mem_image,Prod.exists,mem_product,mem_range]
  constructor
  · rintro ⟨w,j,⟨g,t⟩,e⟩
    exact ⟨w,g,j,t,e⟩
  rintro ⟨w,g,j,t,e⟩
  exact ⟨w,j,⟨g,t⟩,e⟩

theorem cardinal (s : Finset ℕ) (k : ℕ) : #(puntos s k)≤#s*k := by
  apply card_image_le.trans
  rw [card_product,card_range]

theorem miembro : z∈muestra s ↔ ∃ w∈s, ∃ i, tramo w i ∧ iterar i w=z := by
  rw [muestra,posicion]
  constructor
  · rintro ⟨w,g,j,t,e⟩
    exact ⟨w,g,16+j,⟨by omega,by omega⟩,e⟩
  rintro ⟨w,g,i,⟨u,v⟩,e⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  exact ⟨w,g,j,by omega,e⟩

theorem contiene (u : s ⊆ r) : muestra s ⊆ muestra r := by
  intro z a
  obtain ⟨w,g,h⟩ := miembro.mp a
  exact miembro.mpr ⟨w,u g,h⟩

theorem tamano (p : origenes s) : #s≤#(muestra s) ∧ #(muestra s)≤#s*29 := by
  refine ⟨?_,cardinal s 29⟩
  have h : s.image (iterar 16) ⊆ muestra s := by
    intro z a
    obtain ⟨w,g,rfl⟩ := mem_image.mp a
    exact miembro.mpr ⟨w,g,16,⟨le_rfl,by decide⟩,rfl⟩
  have t : Set.InjOn (iterar 16) s := fun _ g _ u=>unica (p _ g) (p _ u)
  rw [←card_image_of_injOn t]
  exact card_le_card h

theorem positivo (p : origenes s) : ∀ z∈muestra s, z%3≠0 := by
  intro z h
  obtain ⟨w,g,i,⟨l,_⟩,rfl⟩ := miembro.mp h
  exact despues (p _ g) (by omega)

theorem vecino : y∈cerca s ↔ ∃ x∈s, compara tramo x y := by
  rw [cerca,mem_filter,mem_range,and_iff_right_iff_imp]
  rintro ⟨w,g,_,_,i,j,⟨_,a⟩,⟨_,b⟩,e⟩
  have h : w≤s.sup id := le_sup (f:=id) g
  exact Nat.lt_succ_of_le ((razon e.symm).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) h))

theorem dentro (p : origenes s) : s ⊆ cerca s :=
  fun w g=>vecino.mpr ⟨w,g,p _ g,p _ g,16,16,⟨le_rfl,by decide⟩,⟨le_rfl,by decide⟩,rfl⟩

theorem vecinos (s : Finset ℕ) : origenes (cerca s) := by
  intro w h
  obtain ⟨_,_,_,p,_⟩ := vecino.mp h
  exact p

theorem respaldo (g : bueno y) :
    ∃ w, viajero w ∧ ∃ j<28, iterar (16+j) w=y ∧ iterar (16+j+1) w=T y := by
  obtain ⟨w,p,j,t,e⟩ := (sirve g).2
  exact ⟨w,p,j,by omega,e,by rw [sumar,e,iterar,iterar]⟩

theorem inversa (p : origenes s) (a : T y∈muestra s) (g : bueno y) :
    y∈puntos (cerca s) 28 := by
  obtain ⟨w,b,i,l,e⟩ := miembro.mp a
  obtain ⟨v,q,j,t,d,h⟩ := respaldo g
  have u : compara tramo w v :=
    ⟨p _ b,q,i,16+j+1,l,⟨by omega,by omega⟩,e.trans h.symm⟩
  exact posicion.mpr ⟨v,vecino.mpr ⟨w,b,u⟩,j,t,d⟩

theorem amplia (p : origenes s) : CodexBSumaInversa.amplia (muestra s) (muestra (cerca s)) := by
  rintro _ a y g rfl
  obtain ⟨v,b,j,t,e⟩ := posicion.mp (inversa p a g)
  exact posicion.mpr ⟨v,b,j,by omega,e⟩

theorem sueltos (p : origenes s) :
    CodexBSumaInversa.previo (muestra s) \ muestra s ⊆ puntos (cerca s \ s) 28 := by
  intro y a
  obtain ⟨g,c⟩ := mem_sdiff.mp a
  obtain ⟨z,b,v⟩ := mem_biUnion.mp g
  obtain ⟨q,rfl⟩ := CodexBSumaInversa.entrada v
  obtain ⟨w,d,j,t,e⟩ := posicion.mp (inversa p b q)
  have h : w∉s := fun r=>c (posicion.mpr ⟨w,r,j,by omega,e⟩)
  exact posicion.mpr ⟨w,mem_sdiff.mpr ⟨d,h⟩,j,t,e⟩

theorem incluye (g : grupo tramo x y) : CodexBRedDePlazo.grupo 44 x y :=
  CodexBRedConRelevos.acota (fun _ _ a=>a.2) g

end CodexBRedInterior44
#print axioms CodexBRedInterior44.tamano
#print axioms CodexBRedInterior44.amplia
#print axioms CodexBRedInterior44.sueltos
#print axioms CodexBRedInterior44.incluye
