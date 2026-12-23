import CodexBPatronPrefijo

/- Codex B · Se fija la banda del precio final. Un tramo de precio
   inverso un poco superior a uno producirá la diferencia de destinos
   bajo traslación sin salir de la banda. -/
namespace CodexBPatronCoste
open Salidas Reinicios CodexBPrecioPrefijo CodexBEntradasFijas
open CodexBIntervalosV CodexBPatronPrefijo
variable {p q m i c a J K : ℕ} {u v r w : ℝ}

theorem base (f : 2*q≤m) : q*2^m≤3^m := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le f
  rw [pow_add,pow_add,←mul_assoc,pow_mul 2,pow_mul 3]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (by decide) _)
  exact le_trans (Nat.mul_le_mul_right _ (Nat.lt_pow_self (a:=2) (by decide)).le)
    (by rw [←mul_pow];exact Nat.pow_le_pow_left (by decide) q)

theorem tramo (l : 0≤u) (f : u<v) : ∃ c m, 0<m ∧ m≤c ∧ u<coste c m ∧ coste c m<v := by
  obtain ⟨p,q,b,g,j,t⟩ := racional l f
  obtain ⟨r,s,_,h,e,d⟩ := racional (l.trans j.le) t
  obtain ⟨_,k⟩ := CodexBVentanaRacional.intervalo g (entre g h e)
  have n : q≤p*3^(2*q) := le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0<2^(2*q)))
    ((base le_rfl).trans (Nat.le_mul_of_pos_left _ b))
  obtain ⟨i,_,a,x,y⟩ := k _ n
  have w := ((base (by omega : 2*q≤2*q+i)).trans
    (Nat.le_mul_of_pos_left _ b)).trans_lt x
  exact ⟨a,2*q+i,by omega,le_of_not_gt (fun f=>w.not_ge
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) f.le))),ubica g h j d ⟨x,y⟩⟩

def Cabe (a J : ℕ) (v : ℝ) := ∀ i≤J, v≤coste i (peso i a)

theorem diseno (a J : ℕ) (l : 0≤u) (f : u<v) (s : 1<r) :
    ∃ c m, 0<m ∧ m≤c ∧ ∃ d : ℝ, 1<d ∧ d≤r ∧ ∀ w : ℝ, 1<w → w<d →
      let W:=coste (J+c) (peso J a+m)
      u<W*w ∧ W*w<v ∧ W*w<W*(3/2) := by
  let C := coste J (peso J a)
  have n : 0<C := positivo _ _
  obtain ⟨c,m,p,q,b,t⟩ := tramo (div_nonneg l n.le) (div_lt_div_of_pos_right f n)
  rw [div_lt_iff₀ n,mul_comm] at b
  rw [lt_div_iff₀ n,mul_comm] at t
  let W := C*coste c m
  have e : 0<W := mul_pos n (positivo _ _)
  have g : 1<v/W := (one_lt_div e).mpr t
  refine ⟨c,m,p,q,min r (min (3/2) (v/W)),lt_min s (lt_min (by norm_num) g),min_le_left _ _,?_⟩
  intro w z y
  have h := y.trans_le (min_le_right _ _)
  dsimp
  rw [producto]
  exact ⟨b.trans (lt_mul_of_one_lt_right e z),
    by rw [mul_comm];exact (lt_div_iff₀ e).mp (h.trans_le (min_le_right _ _)),
    mul_lt_mul_of_pos_left (h.trans_le (min_le_left _ _)) e⟩

theorem antes (p : Copia a J K i) (s : Cabe a J v) (t : r<v) :
    ∀ j≤J, r<coste j (peso j i) := by
  obtain ⟨k,rfl⟩ := p
  intro j h
  rw [(prefijo _ _ _ _).2 j h]
  exact t.trans_le (s j h)

theorem chica (s : Cabe a J v) (t : coste (J+c) (peso J a+m)*w<v) : coste c m*w<1 := by
  apply lt_of_mul_lt_mul_left _ (positivo J (peso J a)).le
  rw [←mul_assoc,←producto,mul_one]
  exact t.trans_le (s _ le_rfl)

end CodexBPatronCoste

#print axioms CodexBPatronCoste.tramo
#print axioms CodexBPatronCoste.diseno

