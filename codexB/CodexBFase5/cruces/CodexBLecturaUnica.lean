import CodexBTextoDeUves

/- Codex B · Si dos palabras tienen la misma longitud en pasos
   de T y comparten un solo origen, sus formas abiertas son iguales.
   La relación de extremos de todas sus filas coincide. -/
namespace CodexBLecturaUnica
open CodexBTextoDeUves CodexBCuentaCatorce CodexBCorteExacto CodexBNudoCorto
open CodexBDoceIntermedios (columna)
open Pieza
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes pares
variable {r s m x y z a : ℕ} {d e : Pieza} {L K : List Pieza}

def entera : Pieza → Prop
  | una _ _ => True
  | dos r s => ¬(emite r ∧ columna (s%9))

def plena (L : List Pieza) := ∀ d∈L, entera d

theorem estable (d : Pieza) : plena (abre d) := by
  cases d with
  | una _ _ => simp [plena,abre,entera]
  | dos r s =>
    rw [abre];split
    · simp [plena,entera]
    · rename_i h
      simpa [plena,entera] using h

theorem completa (L : List Pieza) : plena (lista L) := by
  intro d h
  obtain ⟨p,_,q⟩ := List.mem_flatMap.mp h
  exact estable p d q

theorem suma (L : List Pieza) : largo (lista L)=largo L := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    change largo (abre d++lista L)=paso d+largo L
    cases d with
    | una _ _ => simp only [abre,List.cons_append,List.nil_append,largo,ih]
    | dos r s =>
      rw [abre];split <;> simp only [List.cons_append,List.nil_append,largo,paso,ih]
      omega

theorem imposible (p : entera (dos r s)) (h : Nudo r s x y)
    (w : CodexBDosExcepciones.Cita a m 14 x z) : False := by
  have f : a=r := w.1.2.symm.trans h.1.2
  subst a
  have c := pertenece.mp (pertenece_si h w)
  exact p ⟨clase.mpr c.2.2.2,c.2.2.1⟩

theorem primero (p : entera d) (q : entera e) (h : enlace d x y) (g : enlace e x z) :
    d=e ∧ y=z := by
  cases d with
  | una r s =>
    cases e with
    | una a m =>
      rw [enlace] at h g
      obtain ⟨b,c⟩ := solo_uno h (r:=r) (s:=m)
        (by have w : a=r := g.1.2.symm.trans h.1.2; rwa [←w])
      exact ⟨by rw [b,h.1.2.symm.trans g.1.2],c⟩
    | dos _ _ => exact (imposible q g h).elim
  | dos r s =>
    cases e with
    | una _ _ => exact (imposible p h g).elim
    | dos a m =>
      rw [enlace] at h g
      obtain ⟨b,c⟩ := adelante h g
      exact ⟨by rw [b,h.1.2.symm.trans g.1.2],c⟩

theorem igual (p : plena L) (q : plena K) (t : largo L=largo K) (h : lee L x y) (g : lee K x z) :
    L=K ∧ y=z := by
  induction L generalizing x K with
  | nil =>
    cases K with
    | nil => exact ⟨rfl,Eq.trans (Eq.symm h) g⟩
    | cons d K => cases d <;> simp only [largo,paso] at t <;> omega
  | cons d L ih =>
    cases K with
    | nil => cases d <;> simp [largo,paso] at t
    | cons e K =>
      rw [lee] at h g
      obtain ⟨w,a,b⟩ := h
      obtain ⟨u,c,f⟩ := g
      obtain ⟨rfl,rfl⟩ := primero (p d (by simp)) (q e (by simp)) a c
      rw [largo,largo] at t
      obtain ⟨rfl,hz⟩ := ih (fun k l=>p k (List.mem_cons_of_mem _ l))
        (fun k l=>q k (List.mem_cons_of_mem _ l)) (Nat.add_left_cancel t) b f
      exact ⟨rfl,hz⟩

theorem unica (t : largo L=largo K) (h : lee L x y) (g : lee K x z) :
    lista L=lista K ∧ y=z :=
  igual (completa L) (completa K) (by rw [suma,suma,t]) ((conserva _ _ _).mpr h)
    ((conserva _ _ _).mpr g)

theorem una_fila (t : largo L=largo K) (h : lee L x y) (g : lee K x z) :
    ∀ u v, lee L u v ↔ lee K u v := by
  intro u v
  rw [←conserva L,←conserva K,(unica t h g).1]

end CodexBLecturaUnica
#print axioms CodexBLecturaUnica.completa
#print axioms CodexBLecturaUnica.suma
#print axioms CodexBLecturaUnica.unica
#print axioms CodexBLecturaUnica.una_fila
