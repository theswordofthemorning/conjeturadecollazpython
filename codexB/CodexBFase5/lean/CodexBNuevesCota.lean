import CodexBNueves

/- Codex B · N cifras nueve en la fracción garantizada, cualquiera
   que sea N. Acepta cualquier factor adicional de la resolución,
   incluidas todas las precisiones ternarias. -/
namespace CodexBNuevesCota
open Salidas Finset CodexBNueves
variable {n k t c m s N u : ℕ}

def fuera (m n c u : ℕ) :=
  ((aparte m n c) ×ˢ (range u)).image (fun p=>p.1+32^n*p.2)

def Gana (m c d D s : ℕ) := ∀ r<m, ∀ j,
  c*iterar d (r+m*(s+D*j))<r+m*(s+D*j)

theorem vale (a : 0<c) (l : s<32^n*u) (h : s∉fuera m n c u) :
    Gana m c (5*n) (32^n*u) s := by
  have f : 0<32^n := by positivity
  have p : s%32^n∉aparte m n c := by
    intro e
    apply h
    exact mem_image.mpr ⟨(s%32^n,s/32^n),mem_product.mpr
      ⟨e,mem_range.mpr ((Nat.div_lt_iff_lt_mul f).mpr (by rw [mul_comm];exact l))⟩,
      Nat.mod_add_div s _⟩
  intro r v j
  have z := descenso v (Nat.mod_lt s f) p a (s/32^n+u*j)
  rw [mul_add (32^n),←add_assoc (s%32^n),Nat.mod_add_div,←mul_assoc (32^n) u j] at z
  exact z

theorem cantidad (m n c u : ℕ) : #(fuera m n c u)≤(c+m)*29^n*u := by
  unfold fuera
  refine card_image_le.trans ?_
  rw [card_product,card_range]
  apply Nat.mul_le_mul_right
  refine (cuenta _ _ _).trans ?_
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)) le_rfl

theorem letras (k n : ℕ) (l : 24*k≤n) : 10^k*29^n≤32^n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,pow_add 32,pow_mul,pow_mul,←mul_assoc,←mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide +kernel) _)
    (Nat.pow_le_pow_left (by decide) _)

theorem cifras (u' : 0<u) (l : 24*(N+k)≤n) (e : c+m<10^k) :
    10^N*#(fuera m n c u)<32^n*u := by
  calc
    _ ≤ 10^N*((c+m)*29^n*u) := Nat.mul_le_mul_left _ (cantidad _ _ _ _)
    _ < 10^N*(10^k*29^n*u) := by gcongr
    _ = 10^(N+k)*29^n*u := by rw [pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (letras _ _ l)

theorem simultaneas (p : 0<u) (l : 24*(N+6)≤n) :
    ∃ A : Finset ℕ, 10^N*#A<32^n*u ∧ ∀ s<32^n*u, s∉A →
      Gana 589824 100000 (5*n) (32^n*u) s :=
  ⟨_,cifras p l (by decide),fun _ h t=>vale (by decide) h t⟩

end CodexBNuevesCota

#print axioms CodexBNuevesCota.vale
#print axioms CodexBNuevesCota.cantidad
#print axioms CodexBNuevesCota.cifras
#print axioms CodexBNuevesCota.simultaneas

