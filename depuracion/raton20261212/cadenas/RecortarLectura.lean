/- Restricción a [u,u+k). Si no llega a caber un período, se
   etiqueta con la longitud completa del fragmento. -/
import DilemaAlturas
namespace Camaleonas.Repeticiones
open Salidas Finset
variable {u k n x t H : ℕ} {p : Parte} {S : Finset Parte}

def recorte (u k : ℕ) (p : Parte) : Parte :=
  let l := min (u+k) (p.a+p.l)-max u p.a
  ⟨max u p.a-u, l, min p.h l⟩

theorem pertenece (ht : t<k) : dentro (recorte u k p) t ↔ dentro p (u+t) := by
  simp only [dentro,recorte]
  omega

theorem recortada (hp : Palabra x n p) (ht : 0<(recorte u k p).l) :
    Palabra (iterar u x) k (recorte u k p) := by
  have := hp.positivo
  simp only [recorte] at ht
  constructor
  · simp only [recorte]; omega
  · exact min_le_right _ _
  · simp only [recorte]; omega
  intro t hi he
  have hh : (recorte u k p).h=p.h := by simp only [recorte] at hi he ⊢; omega
  rw [hh,←sumar,←sumar,←add_assoc]
  apply hp.periodo
  all_goals simp only [recorte] at hi he; omega

def cortar (S : Finset Parte) (u k : ℕ) :=
  (S.filter (fun p => 0<(recorte u k p).l)).image (recorte u k)

theorem restriccion (hl : Lectura x n S) (hu : u+k≤n) :
    Lectura (iterar u x) k (cortar S u k) := by
  constructor
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hs,ht⟩ := mem_filter.mp hp
    exact recortada (hl.palabras p hs) ht
  intro t ht
  obtain ⟨p,⟨hp,hd⟩,he⟩ := hl.unica (u+t) (by omega)
  have h := (pertenece ht).mpr hd
  have hv : 0<(recorte u k p).l := by unfold dentro at h; omega
  refine ⟨recorte u k p,⟨mem_image_of_mem _ (mem_filter.mpr ⟨hp,hv⟩),h⟩,?_⟩
  rintro q ⟨hq,hq'⟩
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
  exact congrArg (recorte u k) (he r ⟨(mem_filter.mp hr).1,(pertenece ht).mp hq'⟩)

theorem cantidad (S : Finset Parte) (u k : ℕ) : (cortar S u k).card≤S.card :=
  card_image_le.trans (card_filter_le _ _)

theorem recorte_tope (he : ∀ p ∈ S, p.h≤H) (u k : ℕ) :
    ∀ q ∈ cortar S u k, q.h≤H := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  exact (min_le_left _ _).trans (he p (mem_filter.mp hp).1)

#print axioms pertenece
#print axioms recortada
#print axioms restriccion
#print axioms cantidad
#print axioms recorte_tope
end Camaleonas.Repeticiones
