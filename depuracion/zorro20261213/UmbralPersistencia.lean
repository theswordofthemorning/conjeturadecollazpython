/- Umbral suficiente por componente, a cualquier plazo. -/
import MasaCono
namespace UmbralPersistencia
open FranjaCono TrasladoCono IndiceOnce.Conos InduccionImpares
open RedHuellas Copa Salidas

variable {p q D A B C K n L H y v : Nat} {c : Nat → Nat}

theorem cotaCubierta {f : Nat → Prop} (cubre : Cubre L H y n f) (w : Pesos p q D A B C) (t : Tabla D A B C K c)
    (g : y%9=2) (z : 4*y≤n) (b : 16*n<9*L+2) :
    (3*n)^p < (5*K*contar f L)^q*(8*y)^p := by
  obtain ⟨a,h,j,e⟩ := raiz (H:=H) g (show 16*(4*y)<9*L+2 by omega)
  have r := potenciaDeVisitas w t cubre h (show a≤n by omega) b e
  have m : visitas L f a ≤ contar f L :=
    incluir (fun _ u => u.1) _
  calc
    _ = n^p*3^p := by rw [Nat.mul_comm 3, Nat.mul_pow]
    _ ≤ (c a)^q*n^p*3^p := Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (t.rango a h.2.1).1))
    _ < (5*K*visitas L f a)^q*a^p*3^p := Nat.mul_lt_mul_of_pos_right r (Nat.pow_pos (by decide))
    _ = (5*K*visitas L f a)^q*(3*a)^p := by rw [Nat.mul_pow 3]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ m) _) (Nat.pow_le_pow_left j _)

theorem cota (w : Pesos p q D A B C) (t : Tabla D A B C K c)
    (g : y%9=2) (z : 4*y≤n) (b : 16*n<9*L+2) :
    (3*n)^p < (5*K*masa L H y n)^q*(8*y)^p :=
  cotaCubierta (f:=Banda L H y n) (fun _ h u v => extremo h u v b) w t g z b

theorem incondicional (g : y%9=2) (z : 4*y≤n) (b : 16*n<9*L+2) :
    (3*n)^3 < (9335*masa L H y n)^5*(8*y)^3 := by
  have w : Pesos 3 5 16777216 7302707 14117462 21398072 :=
    ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact cota w (todasFilas pequena) g z b

theorem conFilas {t : Nat} {f : Nat → Nat}
    (r : Finita t 16777216 4751659 12912955 24264030 K f)
    (g : y%9=2) (z : 4*y≤n) (b : 16*n<9*L+2) :
    (3*n)^91 < (5*K*masa L H y n)^100*(8*y)^91 :=
  cota noventaUno (todasFilas r) g z b

theorem mismoMinimo {M J : Nat} (u : L≤M) (z : H≤J)
    (h : ¬Menor v M J) : ¬Menor v L H := by
  rintro ⟨l,r,t,e⟩
  exact h ⟨l,r,t,SalidaInterior.ampliar e u z⟩

def Persiste (v : Nat) := ∀ L H, ¬Menor v L H

theorem existeMinimo {x : Nat} (s : 0<x) (b : ¬Llega x) :
    ∃ v, 0<v ∧ Elegido v ∧ ¬Llega (origen v) ∧ Persiste v := by
  have d : ∃ v, Elegido v ∧ ¬Llega (origen v) := by
    apply Classical.byContradiction
    intro u
    exact b (todos.mpr (fun v e => Classical.byContradiction (fun q => u ⟨v,e,q⟩)) x s)
  obtain ⟨v,e,t⟩ := d
  induction v using Nat.strongRecOn with
  | ind v ih =>
    have h : 0<v := by
      by_cases z : v=0
      · subst v; exact (t ⟨1,rfl⟩).elim
      omega
    by_cases a : Persiste v
    · exact ⟨v,h,e,t,a⟩
    apply Classical.byContradiction
    intro f
    apply a
    intro L H
    rintro ⟨u,j,k,r⟩
    exact f (ih u j k (fun p => t ((mismo_fin (reunion r)).mpr p)))

theorem suficiente (w : Pesos p q D A B C) (t : Tabla D A B C K c)
    (alto : ∀ v, 0<v → Elegido v → ∃ L H n M,
      4*origen v≤n ∧ 16*n<9*L+2 ∧
      (5*K*M)^q*(8*origen v)^p≤(3*n)^p ∧ (¬Menor v L H → masa L H (origen v) n≤M)) :
    ∀ x, 0<x → Llega x := by
  intro x s
  apply Classical.byContradiction
  intro b
  obtain ⟨v,h,e,_,a⟩ := existeMinimo s b
  obtain ⟨L,H,n,M,z,g,j,k⟩ := alto v h e
  have d := cota (H:=H) w t (show origen v%9=2 by unfold origen; split <;> omega) z g
  exact Nat.not_lt_of_ge (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (k (a L H))) _)) j) d

end UmbralPersistencia
#print axioms UmbralPersistencia.cotaCubierta
#print axioms UmbralPersistencia.cota
#print axioms UmbralPersistencia.incondicional
#print axioms UmbralPersistencia.conFilas
#print axioms UmbralPersistencia.mismoMinimo
#print axioms UmbralPersistencia.existeMinimo
#print axioms UmbralPersistencia.suficiente
