import CodexBPerfil31483

/- Codex B · Igualdad de la información de radio y módulo fijos
   frente a la decisión de mínimo en la red ampliada. -/
namespace CodexBBolasGemelas17
open CodexBPrueba31483 CodexBDosRectas17 CodexBRedDePlazo
open CodexBSegmento31483 CodexBRedesEn31483 CodexBPerfil31483
open CodexBEleccionDeRuta CodexBPararOCambiar CodexBDosSubfamilias17
open CodexBBola31483 CodexBSinTabla17
variable {q r n m k : ℕ} {f D : ℕ → Prop}

def iguales (q r n m : ℕ) :=
  Perfil n r ∧ Perfil m r ∧ ∀ i≤r, F n i ≡ F m i [MOD q] ∧ X n i ≡ X m i [MOD q]

theorem dos (h : 0<q) (r L : ℕ) :
    ∃ k≥r+L, ∃ a b c d : ℕ, 0<b ∧ 0<d ∧ ∀ i j,
      contrarios q k (a+b*i) (c+d*j) ∧ iguales q r (a+b*i) (c+d*j) := by
  obtain ⟨e,m,p,v⟩ := Nat.exists_eq_two_pow_mul_odd h.ne'
  have o : Odd (177147*m) := (by decide : Odd 177147).mul p
  let k := r+L+e
  obtain ⟨a,b,t,s⟩ := cada (parada k) o
  obtain ⟨c,d,u,z⟩ := cada (cambio k) o
  have l : r≤k := by unfold k;omega
  refine ⟨k,by unfold k;omega,a,b,c,d,t,u,fun i j=>?_⟩
  obtain ⟨w,g⟩ := s i
  obtain ⟨y,f⟩ := z j
  have a0 := g.of_dvd (dvd_mul_right _ _)
  have b0 := f.of_dvd (dvd_mul_right _ _)
  have h0 := compara_serie (a:=17*r+e) (by unfold k;omega) p w y g f
  have eq : a+b*i ≡ c+d*j [MOD 2^(17*r)*q] := by
    rw [v,←mul_assoc,←pow_add]
    exact h0.1
  refine ⟨compara (eq.of_dvd (dvd_mul_left _ _)) w y a0 b0,?_⟩
  obtain ⟨_,g,_⟩ := w
  obtain ⟨_,f,_⟩ := y
  exact ⟨perfil g a0 l,perfil f b0 l,fun _ a=>mismos g f eq a l⟩

theorem distancia (h : 0<q) (r H : ℕ) :
    ∃ n m, H≤n ∧ H≤m ∧ iguales q r n m ∧ primera (A n) ∧
      (∀ y, bola (A m) r y → A m≤y) ∧
      ∃ z, grupo 17 (A m) (B z) ∧ 2^(r+1)*B z<A m := by
  obtain ⟨k,t,a,b,c,d,u,v,g⟩ := dos h r 0
  obtain ⟨s,w⟩ := g H H
  have p := Nat.mul_le_mul_right H u
  have l := Nat.mul_le_mul_right H v
  refine ⟨a+b*H,c+d*H,by omega,by omega,w,s.2.2.2.2.2.1,?_,?_⟩
  · intro y m
    obtain ⟨i,_,rfl⟩ := (w.2.1.todos y).mp m
    rw [←w.2.1.inicial]
    exact (w.2.1.ordenados _ (by omega) _ (by omega)).mpr (by omega)
  obtain ⟨z,y,e⟩ := s.2.2.2.2.2.2.2.2.2
  exact ⟨z,y,lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0<2) (show r+1≤k+1 by omega))) e⟩

theorem imposible (p : decideRed D) (h : 0<q) (r H : ℕ)
    (fijo : ∀ n m, H≤n → H≤m → iguales q r n m → (f n ↔ f m)) :
    ¬(∀ n, H≤n → (f n ↔ D (A n))) := by
  obtain ⟨n,m,a,b,g,y,_,z,t,w⟩ := distancia h r H
  intro e
  have l := (p.2 _ ((e m b).mp ((fijo _ _ a b g).mp ((e n a).mpr (p.1 _ y))))) _ t
  have u : 1≤2^(r+1) := by change 0<2^(r+1);positivity
  have := Nat.mul_le_mul_right (B z) u
  omega

end CodexBBolasGemelas17
#print axioms CodexBBolasGemelas17.dos
#print axioms CodexBBolasGemelas17.distancia
#print axioms CodexBBolasGemelas17.imposible
