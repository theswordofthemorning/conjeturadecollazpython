import CodexBBarreraEmparejar

/- Codex B · Toda pareja de rectas reducidas distintas deja
   al menos un coeficiente binomial central de casillas sin
   reunión uniforme al refinar D bits. Incluye pasos iguales. -/
namespace CodexBHuecosBinomiales
open Finset Salidas Reinicios CodexBPendientesImpares CodexBBarreraEmparejar
open CodexBRepartoBinomial
attribute [local irreducible] T iterar peso
variable {x y a b D r m s t : ℕ}

def Une (D x a y b n : ℕ) := forma D (x+a*n) a=forma D (y+b*n) b
instance (D x a y b n : ℕ) : Decidable (Une D x a y b n) := by unfold Une;infer_instance
def bien (D x a y b : ℕ) := (range (2^D)).filter (Une D x a y b)

theorem balance (h : a<b) (g : 3^s*a=3^t*b) : ∃ m, 0<m ∧ s=t+m ∧ 3^m*a=b := by
  have u : t<s := by
    by_contra! l
    have z := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0<3) l)
    exact (z.trans_lt (Nat.mul_lt_mul_of_pos_left h (by positivity))).ne g
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le u.le
  rw [pow_add,mul_assoc] at g
  exact ⟨m,by omega,rfl,Nat.eq_of_mul_eq_mul_left (by positivity) g⟩

theorem mismo (p : Odd a) (e : 3^m*a=b)
    (g : Une D x a y b r) : peso D (x+a*r)=peso D (y+b*r)+m := by
  have z := congrArg Prod.snd g
  change 3^peso D (x+a*r)*a=3^peso D (y+b*r)*b at z
  rw [←e,←mul_assoc,←pow_add,e] at z
  have v := Nat.odd_iff.mp p
  exact Nat.pow_right_injective (by decide : 2≤3) (Nat.mul_right_cancel (by omega : 0<a) z)

theorem margen (m D k : ℕ) (p : 0<m) : D.choose k≤banda D k m := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [banda,sum_range_add,sum_range_one,add_zero]
  exact Nat.le_add_right _ _

theorem desigual (p : Odd a) (q : Odd b) (h : a<b) (D x y k : ℕ) :
    #(bien D x a y b)+D.choose k≤2^D := by
  by_cases s : (bien D x a y b).Nonempty
  · obtain ⟨r,e⟩ := s
    have g := congrArg Prod.snd ((mem_filter.mp e).2)
    obtain ⟨m,u,_,v⟩ := balance h g
    have z := barrera (d:=D) (x:=x) (y:=y) (m:=m) (f:=id) p q
      (filter_subset (Une D x a y b) (range (2^D)))
      (fun _ t=>mem_range.mp (mem_filter.mp t).1) (fun _ _ _ _ t=>t)
      (fun _ t=>mismo p v (mem_filter.mp t).2) k
    exact (Nat.add_le_add_left (margen m D k u) _).trans z
  rw [not_nonempty_iff_eq_empty.mp s,card_empty,zero_add]
  exact Nat.choose_le_two_pow D k

theorem suma (D x a y b : ℕ) :
    #(bien D x a y b)=∑ i ∈ range (2^D), if Une D x a y b i then 1 else 0 := by
  simp [sum_boole,bien]

theorem parte (f : ℕ → ℕ) (N : ℕ) :
    (∑ i ∈ range (2*N), f i)=(∑ i ∈ range N, f (2*i))+(∑ i ∈ range N, f (1+2*i)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ (fun i=>f (2*N+i)) 1,sum_range_one,
      sum_range_succ (fun i=>f (2*i)),sum_range_succ (fun i=>f (1+2*i))]
    simp only [add_zero,add_comm (2*N) 1]
    omega

def nuevo (x a : ℕ) := 3^(x%2)*a

theorem hija (D x a r n : ℕ) :
    forma (D+1) (x+a*(r+2*n)) a=
    forma D (T (x+a*r)+nuevo (x+a*r) a*n) (nuevo (x+a*r) a) := by
  have t := alzar 1 (x+a*r) (a*n)
  have g : T (x+a*r+2*(a*n))=T (x+a*r)+nuevo (x+a*r) a*n := by
    rw [nuevo,mul_assoc]
    simpa only [pow_one,peso,add_zero,iterar] using t.1
  rw [forma,forma,show x+a*(r+2*n)=x+a*r+2*(a*n) by ring,iterar,peso,g,
    show (x+a*r+2*(a*n))%2=(x+a*r)%2 by omega,add_comm (_%2),pow_add,mul_assoc]
  rfl

theorem divide (D x a y b : ℕ) :
    #(bien (D+1) x a y b)=#(bien D (T x) (nuevo x a) (T y) (nuevo y b))+
      #(bien D (T (x+a)) (nuevo (x+a) a) (T (y+b)) (nuevo (y+b) b)) := by
  have t (r n : ℕ) :
      Une (D+1) x a y b (r+2*n) ↔
        Une D (T (x+a*r)) (nuevo (x+a*r) a) (T (y+b*r)) (nuevo (y+b*r) b) n := by
    rw [Une,Une,hija,hija]
  have u (n : ℕ) : Une (D+1) x a y b (2*n) ↔ Une D (T x) (nuevo x a) (T y) (nuevo y b) n :=
    by simpa using t 0 n
  rw [suma,suma,suma,pow_succ',parte]
  simp only [u,t 1,mul_one]

theorem separa (p : Odd a) (h : x≠y) : T x≠T y ∨ nuevo x a≠nuevo y a := by
  have v := Nat.odd_iff.mp p
  unfold nuevo T
  rcases Nat.mod_two_eq_zero_or_one x with u|u <;>
    rcases Nat.mod_two_eq_zero_or_one y with w|w <;> simp [u,w] <;> omega

theorem limite (p : Odd a) (q : Odd b) (h : x≠y ∨ a≠b) (D k : ℕ) :
    #(bien D x a y b)+D.choose k≤2^D := by
  induction D generalizing k x y a b with
  | zero =>
    have e : bien 0 x a y b=∅ := by
      ext n
      simp only [bien,mem_filter,mem_range,pow_zero,Une,forma,Prod.mk.injEq,iterar,peso,
        one_mul,notMem_empty,iff_false]
      intro r
      obtain ⟨l,v⟩ := r.2
      subst b
      exact h.elim (fun w=>w (Nat.add_right_cancel l)) (fun w=>w rfl)
    rw [e,card_empty,zero_add]
    exact Nat.choose_le_two_pow 0 k
  | succ D ih =>
    rcases lt_trichotomy a b with u|rfl|u
    · exact desigual p q u _ _ _ _
    · have v := h.resolve_right (by simp)
      have o (x : ℕ) : Odd (nuevo x a) := ((by decide : Odd (3:ℕ)).pow).mul p
      rw [divide,pow_succ,mul_two]
      have s := ih (o x) (o y) (separa p v)
      have t := ih (o (x+a)) (o (y+a)) (separa p (by omega))
      cases k with
      | zero =>
        have l := Nat.add_le_add (s 0) (t 0)
        simp only [Nat.choose_zero_right] at l ⊢
        omega
      | succ k =>
        rw [Nat.choose_succ_succ]
        have := Nat.add_le_add (s k) (t k.succ)
        omega
    rw [show bien (D+1) x a y b=bien (D+1) y b x a by
      ext i;simp [bien,Une,eq_comm]]
    exact desigual q p u _ _ _ _

end CodexBHuecosBinomiales
#print axioms CodexBHuecosBinomiales.desigual
#print axioms CodexBHuecosBinomiales.hija
#print axioms CodexBHuecosBinomiales.divide
#print axioms CodexBHuecosBinomiales.separa
#print axioms CodexBHuecosBinomiales.limite

