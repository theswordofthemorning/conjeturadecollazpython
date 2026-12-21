import AlturasPar
import FueraBordes

/- Visitantes en el corte 16. Se amplía la condición exacta de
   pendiente para obtener un conjunto con secciones inferiores finitas. -/
namespace VentajaPar
open Salidas Reinicios Set

def g0 (a z n : ℕ) (k : ℤ) : ℤ :=
  (peso 16 a:ℤ) + k - (peso n z:ℤ)

def inicio (a z n : ℕ) (k : ℤ) : Par :=
  fisico (g0 a z n k) (iterar 16 a) (iterar n z)

def candidatos (a : ℕ) : Set Par :=
  {s | ∃ (z n : ℕ) (k : ℤ), 0 < z ∧ z < a ∧ 3*(n:ℤ) ≤ 5*k + 80 ∧ s = inicio a z n k}

def separa (a : ℕ) :=
  ∀ z, 0 < z → z < a → ∀ n h : ℕ,
    iterar n z + 2^h < (iterar 16 a+1)*3^h ∨ (iterar 16 a+1)*3^h ≤ iterar n z

theorem finitos {a : ℕ} (ha : a≤75497472) (G : ℤ) :
    {s ∈ candidatos a | s.g ≤ G}.Finite := by
  obtain ⟨B,q⟩ := interceptos ha
  let N := (10*G+5*(B:ℤ)+160).toNat
  let conjunto := (Iio a) ×ˢ ((Iic N) ×ˢ (Icc (-16:ℤ) (G+(N:ℤ))))
  have p : conjunto.Finite := (finite_lt_nat a).prod
    ((finite_Iic N).prod (finite_Icc _ _))
  apply (p.image (fun u => inicio a u.1 u.2.1 u.2.2)).subset
  rintro s ⟨⟨z,n,k,hz,za,rel,rfl⟩,b⟩
  change g0 a z n k ≤ G at b
  unfold g0 at b
  have e := q z hz za n
  have t := Cota.tope n z
  have m : n ≤ N := by unfold N; omega
  have r : k ∈ Icc (-16:ℤ) (G+(N:ℤ)) := ⟨by omega,by omega⟩
  exact ⟨(z,n,k),⟨za,m,r⟩,rfl⟩

theorem resta {x y : ℕ} {g : ℤ} (h : g ≤ 0)
    (d : y + 2^(-g).toNat < (x+1)*3^(-g).toNat ∨ (x+1)*3^(-g).toNat ≤ y) :
    0 < diferencia g x y ∨ diferencia g x y ≤ -(2^(-g).toNat:ℤ) := by
  unfold diferencia
  rw [base h,one_mul]
  have v : potencia (-g)*A x =
      ((↑((x+1)*3^(-g).toNat) : ℤ)) := by
    simp [potencia,A,mul_comm]
  rw [v]
  have c : (2^(-g).toNat : ℤ) = (↑(2^(-g).toNat:ℕ):ℤ) := by simp
  rw [c]
  unfold A
  omega

theorem separados {a : ℕ} (e : separa a) : ∀ s ∈ candidatos a, dentro s := by
  rintro s ⟨z,n,k,p,q,_,rfl⟩ h
  exact resta (g := g0 a z n k) h (e z p q n _)

theorem elegir {a : ℕ} (ha : a≤75497472) (e : separa a) (G : ℤ) (m : ℕ) :
    ∃ J ≥ m, ∃ L ≥ m, ∀ s ∈ candidatos a,
      G ≤ (preparar J L s).g ∧ s.g-1 ≤ (preparar J L s).g :=
  comun G (separados e) (finitos ha G) m

theorem todos65535 (G : ℤ) (m : ℕ) :
    ∃ J ≥ m, ∃ L ≥ m, ∀ s ∈ candidatos 65535,
      G ≤ (preparar J L s).g ∧ s.g-1 ≤ (preparar J L s).g :=
  elegir (by decide) (fun _ p h => BordesPar.destino16 p h) G m

#print axioms finitos
#print axioms elegir
#print axioms todos65535
end VentajaPar
