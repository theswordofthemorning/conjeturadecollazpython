import ElMismoEntero

/-!
Vicuñas. Proposición 4. Alcance exacto de una perturbación de una flecha.
Los dos relojes son independientes y permiten la fecha cero.
-/
namespace Vicunas.Navidad.Flecha

abbrev Mapa := Nat → Nat
def viaje (f : Mapa) : Nat → Nat → Nat
  | 0, x => x
  | i+1, x => f (viaje f i x)

def Fijar (f : Mapa) (z : Nat) : Mapa := fun x => if x = z then z else f x

def Rectangulo (f : Mapa) (J K x : Nat) : Prop :=
  ∃ y, 0 < y ∧ y < x ∧ ∃ i ≤ J, ∃ j ≤ K, viaje f i x = viaje f j y

def Positivo (f : Mapa) := ∀ y, 0 < y → 0 < f y
def Aislado (f : Mapa) (z : Nat) :=
  ∀ y, 0 < y → y < z → ∀ i, viaje f i y ≠ z

variable {f g : Mapa} {z x y J K : Nat}

theorem primera_diferencia (h : ∀ w, w ≠ z → f w = g w) (x i : Nat) :
    viaje f i x = viaje g i x ∨ ∃ k ≤ i, viaje g k x = z ∧ viaje f k x = z := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rcases ih with e | ⟨k,t,a,b⟩
    · by_cases p : viaje g i x = z
      · exact Or.inr ⟨i,by omega,p,e.trans p⟩
      · exact Or.inl (by rw [viaje,viaje,e,h _ p])
    · exact Or.inr ⟨k,by omega,a,b⟩

/-- Al último uso de la flecha por el visitante, reiniciar en su salida. -/
theorem visitante (h : ∀ w, w ≠ z → f w = g w)
    (p : 0 < f z) (u : f z < x) (b : 0 < y) (l : y < x) (j : Nat) :
    ∃ a, 0 < a ∧ a < x ∧ ∃ r ≤ j, viaje g r a = viaje f j y := by
  induction j with
  | zero => exact ⟨y,b,l,0,by omega,rfl⟩
  | succ j ih =>
    obtain ⟨a,ap,al,r,v,e⟩ := ih
    by_cases d : viaje f j y = z
    · exact ⟨f z,p,u,0,by omega,by rw [viaje,viaje,d]⟩
    · exact ⟨a,ap,al,r+1,by omega,by rw [viaje,viaje,e,h _ d]⟩

theorem mayores (h : ∀ w, w ≠ z → f w = g w)
    (p : 0 < f z) (u : f z < x) (b : 0 < z) (l : z < x) :
    Rectangulo f J K x → Rectangulo g J K x := by
  rintro ⟨a,ap,al,i,v,j,t,e⟩
  rcases primera_diferencia h x i with c | ⟨k,r,q,_⟩
  · obtain ⟨y,yp,yl,r,rj,d⟩ := visitante h p u ap al j
    exact ⟨y,yp,yl,i,v,r,by omega,c.symm.trans (e.trans d.symm)⟩
  · exact ⟨z,b,l,k,by omega,0,by omega,q⟩

theorem coincide (a : Aislado f z) (p : 0 < x) (l : x < z) (i : Nat) :
    viaje f i x = viaje (Fijar f z) i x := by
  have h : ∀ w, w ≠ z → f w = Fijar f z w :=
    fun w b => by unfold Fijar; rw [ite_eq_right b]
  rcases primera_diferencia h x i with e | ⟨k,_,_,e⟩
  · exact e
  · exact False.elim (a x p l k e)

theorem excepto (t : Positivo f) (u : f z < z) (a : Aislado f z)
    (b : 0 < x) (d : x ≠ z) (J K : Nat) :
    Rectangulo f J K x ↔ Rectangulo (Fijar f z) J K x := by
  have p : 0 < z := by omega
  by_cases l : x < z
  · constructor
    · rintro ⟨y,r,s,i,v,j,w,e⟩
      exact ⟨y,r,s,i,v,j,w,by rw [← coincide a b l,← coincide a r (by omega),e]⟩
    · rintro ⟨y,r,s,i,v,j,w,e⟩
      exact ⟨y,r,s,i,v,j,w,by rw [coincide a b l,coincide a r (by omega),e]⟩
  · have h : ∀ w, w ≠ z → f w = Fijar f z w :=
      fun w q => by unfold Fijar; rw [ite_eq_right q]
    have e : Fijar f z z = z := by unfold Fijar; rw [ite_eq_left rfl]
    exact ⟨mayores h (t _ p) (by omega) p (by omega),
      mayores (fun w q => (h w q).symm) (by omega) (by omega) p (by omega)⟩

theorem distinto (t : Positivo f) (u : f z < z) (a : Aislado f z)
    (v : 1 ≤ J) (K : Nat) :
    Rectangulo f J K z ∧ ¬ Rectangulo (Fijar f z) J K z := by
  refine ⟨⟨f z,t _ (by omega),u,1,v,0,by omega,rfl⟩,?_⟩
  rintro ⟨y,p,l,i,_,j,_,e⟩
  have m (k : Nat) : viaje (Fijar f z) k z = z := by
    induction k with
    | zero => rfl
    | succ k ih => rw [viaje,ih]; unfold Fijar; rw [ite_eq_left rfl]
  exact a y p l j ((coincide a p l j).trans (e.symm.trans (m i)))

theorem ternario (y i n : Nat) (h : viaje T i y = 3*n) : 3*n ≤ y := by
  induction i generalizing n with
  | zero => rw [viaje] at h; omega
  | succ i ih =>
    rw [viaje] at h
    change (if viaje T i y % 2 = 0 then viaje T i y / 2 else (3*viaje T i y + 1)/2) = 3*n at h
    split at h
    · have w := ih (2*n) (by omega)
      omega
    · omega

theorem ejemplo (n : Nat) (v : 0 < n) (J K : Nat) (b : 1 ≤ J) :
    (∀ x, 0 < x → x ≠ 6*n →
      (Rectangulo T J K x ↔ Rectangulo (Fijar T (6*n)) J K x)) ∧
    Rectangulo T J K (6*n) ∧ ¬ Rectangulo (Fijar T (6*n)) J K (6*n) := by
  have t : Positivo T := by intro y p; unfold T; split <;> omega
  have u : T (6*n) < 6*n := by unfold T; split <;> omega
  have a : Aislado T (6*n) := by
    intro y _ l i e
    have w := ternario y i (2*n) (by omega)
    omega
  exact ⟨fun _ p d => excepto t u a p d J K,distinto t u a b K⟩

#print axioms excepto
#print axioms distinto
#print axioms ejemplo

end Vicunas.Navidad.Flecha
