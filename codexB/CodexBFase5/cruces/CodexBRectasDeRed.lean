import CodexBSesentaYSiete

/- Codex B · Una pareja concreta fija una coordenada común.
   Se retira el módulo del primer extremo y se coloca el del
   segundo sin perder los demás dígitos. -/
namespace CodexBRectasDeRed
open CodexBTextoDeUves CodexBFilasDeLectura CodexBArranque
variable {x y z u a b c k : ℕ} {L : List Pieza}
def inicio (L : List Pieza) := 589824*2^(14*largo L)
def fin (L : List Pieza) := 589824*3^total L

theorem orden (x i b : ℕ) (u : i<b) : x%589824+589824*i<589824*b := by omega

theorem recta (h : lee L x y) :
    ∃ u < inicio L, ∃ v<fin L, ∃ n, x=u+inicio L*n ∧ y=v+fin L*n ∧
      ∀ k, lee L (u+inicio L*k) (v+fin L*k) := by
  by_cases t : L=[]
  · subst L;rw [lee] at h;subst y
    simp only [inicio,fin,total,largo,pow_zero,mul_one,lee]
    exact ⟨x%589824,Nat.mod_lt _ (by decide),x%589824,Nat.mod_lt _ (by decide),
      x/589824,(Nat.mod_add_div _ _).symm,(Nat.mod_add_div _ _).symm,fun _=>rfl⟩
  obtain ⟨u,i,v,j,p⟩ := filas t h
  obtain ⟨n,e,f⟩ := (p (x/589824) (y/589824)).mp
    (by rw [P,P,Nat.mod_add_div,Nat.mod_add_div];exact h)
  refine ⟨_,orden x _ _ i,_,orden y _ _ j,n,?_,?_,fun k=>?_⟩
  · calc
      x = x%589824+589824*(x/589824) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [e,inicio];ring
  · calc
      y = y%589824+589824*(y/589824) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [f,fin];ring
  simpa only [inicio,fin,P,mul_add,←mul_assoc,←add_assoc] using
    (p _ _).mpr ⟨k,rfl,rfl⟩

theorem desarma (i : u<a) (e : x=u+a*k) (h : x ≡ z [MOD a*c]) :
    ∃ m, z=u+a*m ∧ k ≡ m [MOD c] := by
  have f : x%a=z%a := Nat.ModEq.of_mul_right c h
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i] at f
  have g : z=u+a*(z/a) := by rw [f,Nat.mod_add_div]
  refine ⟨z/a,g,?_⟩
  rw [e,g] at h
  exact Nat.ModEq.mul_left_cancel' (by omega : a≠0) (Nat.ModEq.add_left_cancel' u h)

theorem adelante (p : lee L x y) (h : x ≡ z [MOD inicio L*c]) :
    ∃ w, lee L z w ∧ y ≡ w [MOD fin L*c] := by
  obtain ⟨u,i,v,_,n,e,f,g⟩ := recta p
  obtain ⟨m,rfl,l⟩ := desarma i e h
  exact ⟨_,g m,by rw [f];exact (l.mul_left' _).add_left v⟩

theorem atras (p : lee L x y) (h : y ≡ z [MOD fin L]) :
    ∃ w, lee L w z := by
  obtain ⟨u,_,v,j,n,_,f,g⟩ := recta p
  obtain ⟨m,rfl,_⟩ := desarma (c:=1) (z:=z) j f (by rwa [mul_one])
  exact ⟨_,g m⟩

end CodexBRectasDeRed
#print axioms CodexBRectasDeRed.recta
#print axioms CodexBRectasDeRed.desarma
#print axioms CodexBRectasDeRed.adelante
#print axioms CodexBRectasDeRed.atras
