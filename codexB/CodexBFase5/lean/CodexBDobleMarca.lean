import CodexBDosListas

/- Codex B · Los dos conjuntos aparecen en cada récord de precio
   suficientemente alto, sea cual sea la progresión mixta prescrita.
   Los umbrales dependen del origen y de la precisión. -/
namespace CodexBDobleMarca
open Salidas Reinicios CodexBArbolCima CodexBPrecioPrefijo CodexBEntradasFijas
open CodexBPatronPrefijo CodexBPatronCoste CodexBRecuperaV CodexBPiesPerdidos
open CodexBLotePrefijo CodexBConstanteClase CodexBDosListas CodexBCapasV
variable {a x J K b h i j r t : ℕ} {u v : ℝ}

theorem margen (p : 0<x) : ∃ i, 1<razon x i := by
  suffices ∃ i, 3^peso i x*x<2^i*iterar i x by
    obtain ⟨i,h⟩ := this
    exact ⟨i,by rw [razon,lt_div_iff₀ (by positivity),one_mul];exact_mod_cast h⟩
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases show x%2=0 ∨ x%2=1 by omega with g|g
    · have q : 2*T x=x := by rw [T,ite_eq_left g];omega
      obtain ⟨i,h⟩ := ih (T x) (by omega) (by omega)
      refine ⟨i+1,?_⟩
      rw [iterar,peso,g,zero_add,pow_succ']
      linarith only [h,congrArg (fun t=>3^peso i (T x)*t) q]
    exact ⟨1,by simp [peso,iterar,T,g];omega⟩

theorem posterior (p : 0<x) (r : Marca x b) (l : 2^i*x<b+1) : Conserva b (iterar i x) := by
  obtain ⟨j,g,e⟩ := r
  have u : i<j := by
    by_contra! t
    exact l.not_ge (e ▸ ((CodexBReservaCaja.cota x j).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) t))) : b+1≤2^i*x)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u.le
  rw [sumar] at e
  exact ⟨d,BasesPadres.positivo _ _ p,e,.inr (pieza g (by omega))⟩

theorem en_marcas (p : 0<x) (n : 0<a) (g : iterar J a%3=2) (q : 0<K)
    (s : Cabe a J v) (t : 0≤u) (r : u<v) :
    ∃ B, 0<B ∧ ∀ b h, Marca x b → B*128^h≤b+1 → Doble a J K b h u v := by
  obtain ⟨i,w⟩ := CodexBPerdidasV.primer p
  obtain ⟨j,l⟩ := margen (BasesPadres.positivo i x p)
  obtain ⟨B,f,m⟩ := doble n g q s t r (by omega) l
  refine ⟨B+2^i*x,by omega,?_⟩
  intro b h z v
  have c := (Nat.le_mul_of_pos_right _ (by positivity : 0<128^h)).trans v
  exact m b h (posterior p z (by omega))
    ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans v)

theorem menos (s : Doble a (J+i) (K+j) b h u v) : Doble a J K b h u v := by
  obtain ⟨i,w,t,g,m,n⟩ := s
  have f {Q : ℕ → Prop} {d : ℕ} (t : Lista a (J+d) (K+j) b i w h Q) :
      Lista a J K b i w h Q := by
    obtain ⟨U,r,u⟩ := t
    refine ⟨U,r,?_⟩
    intro z q
    obtain ⟨⟨v,g⟩,s⟩ := u _ q
    exact ⟨⟨2^d*3^j*v,by rw [g,pow_add,pow_add];ring⟩,s⟩
  exact ⟨i,w,t,g,f m,f n⟩

theorem cualquiera (p : 0<x) (n : 0<a) (J K : ℕ) :
    ∃ V : ℝ, 0<V ∧ ∀ u v : ℝ, 0≤u → u<v → v≤V →
      ∃ B, 0<B ∧ ∀ b h, Marca x b → B*128^h≤b+1 → Doble a J K b h u v := by
  obtain ⟨i,w⟩ := CodexBPerdidasV.primer (BasesPadres.positivo J a n)
  rw [←sumar] at w
  refine ⟨1/(3:ℝ)^(J+i),by positivity,?_⟩
  intro u v g h r
  have s : Cabe a (J+i) v := by
    intro d l
    apply le_trans r
    rw [coste,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have t := Nat.pow_le_pow_right (show 0<3 by decide) ((Cota.tope d a).trans l)
    exact_mod_cast t.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<2^d))
  obtain ⟨B,t,f⟩ := en_marcas p n w (Nat.succ_pos K) s g h
  exact ⟨B,t,fun b j z e=>menos (i:=i) (j:=1) (f b j z e)⟩

end CodexBDobleMarca

#print axioms CodexBDobleMarca.margen
#print axioms CodexBDobleMarca.en_marcas
#print axioms CodexBDobleMarca.cualquiera

