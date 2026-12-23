import CodexBPuntoDeLaCita

/- Codex B · No puede haber tres vecinos distintos por debajo.
   Cada par de fechas de dos vecinos distintos dista al menos seis. -/
namespace CodexBDosVecinos
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis CodexBAccesoCita CodexBMinimoPorDescenso
open CodexBPuntoDeLaCita (primera)
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {x y z v i j k : ℕ}

def vecino (x i y : ℕ) := viajero y ∧ i≤10 ∧ iterar i x = iterar 16 y

theorem alinea (p : viajero x) (a : vecino x i y) (b : vecino x j z)
    (_h : i≤j) : iterar (16-j+i) z = iterar 16 y := by
  obtain ⟨k,l,c,_,_⟩ := primera p a.1 a.2.1 a.2.2
  obtain ⟨f,_,d,e,_⟩ := primera p b.1 b.2.1 b.2.2
  have g := CodexBPuntoDeLaCita.unica d c
  subst f
  have r := continua e (i-k)
  rw [add_assoc (16-j),Nat.add_sub_of_le l,a.2.2] at r
  exact r.symm

theorem ordenados (p : viajero x) (a : vecino x i y) (b : vecino x j z)
    (h : i≤j) : y≤z :=
  toca_antes a.1 b.1 (by have := b.2.1;omega) (alinea p a b h).symm

theorem hueco (p : viajero x) (a : vecino x i y) (b : vecino x j z)
    (d : y<z) : i+6≤j := by
  have l : i≤j := le_of_not_gt fun h=>d.not_ge (ordenados p b a h.le)
  have := b.2.1
  have h := (distancia b.1 a.1 d (by omega) (alinea p a b l)).1
  omega

theorem dos (a : baja x y) (b : baja x z) (d : y<z)
    (t : baja x v) : v=y ∨ v=z := by
  obtain ⟨p,q,i,h,e⟩ := entrada.mp a
  obtain ⟨_,r,j,u,f⟩ := entrada.mp b
  obtain ⟨_,s,k,w,g⟩ := entrada.mp t
  have l : vecino x i y := ⟨q,h,e⟩
  have m : vecino x j z := ⟨r,u,f⟩
  have n : vecino x k v := ⟨s,w,g⟩
  have c := hueco p l m d
  rcases lt_trichotomy v y with d0|d0|d0
  · have := hueco p n l d0
    omega
  · exact .inl d0
  have := hueco p l n d0
  rcases lt_trichotomy v z with d1|d1|d1
  · have := hueco p n m d1
    omega
  · exact .inr d1
  have := hueco p m n d1
  omega

theorem enlazados : juntos := by
  intro x y z a b _
  obtain ⟨p,q,i,h,e⟩ := entrada.mp a
  obtain ⟨_,r,j,u,f⟩ := entrada.mp b
  have l : vecino x i y := ⟨q,h,e⟩
  have m : vecino x j z := ⟨r,u,f⟩
  rcases le_total i j with g|g
  · exact ⟨q,r,16,le_rfl,16-j+i,by omega,(alinea p l m g).symm⟩
  exact ⟨q,r,16-i+j,by omega,16,le_rfl,alinea p m l g⟩

theorem minimo (p : viajero x) :
    minima x ↔ ∀ i≤10, ∀ y, viajero y → iterar i x≠iterar 16 y := by
  rw [criterio enlazados]
  constructor
  · exact fun h i l y q e=>h y (entrada.mpr ⟨p,q,i,l,e⟩)
  intro h y a
  obtain ⟨_,q,i,l,e⟩ := entrada.mp a
  exact h i l y q e

theorem una_raiz (a : termina x v) (b : termina y z) : misma x y ↔ v=z :=
  por_raiz enlazados a b

theorem existe_unico (x : ℕ) : ∃! y, termina x y ∧ minima y := by
  obtain ⟨a,h⟩ := existe x
  exact ⟨a,⟨h,es_minimo enlazados h⟩,fun _ t=>unico enlazados t.1 h⟩

end CodexBDosVecinos
#print axioms CodexBDosVecinos.dos
#print axioms CodexBDosVecinos.enlazados
#print axioms CodexBDosVecinos.minimo
#print axioms CodexBDosVecinos.una_raiz
#print axioms CodexBDosVecinos.existe_unico
