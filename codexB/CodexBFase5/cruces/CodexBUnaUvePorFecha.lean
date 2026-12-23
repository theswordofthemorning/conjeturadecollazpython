import CodexBPuntoComunDeLasUves

/- Codex B · En una franja de razón acotada, la misma componente
   de las 39 plantillas aporta un número acotado de viajeros.
   Sirve también si la componente entera fuese infinita. -/
namespace CodexBUnaUvePorFecha
open CodexBRedDeOmar (Misma Minima refl simetrica transitiva)
open CodexBRutaAbierta (Ruta)
open CodexBSufijoDeCinco (escala)
open CodexBPuntoComunDeLasUves (final_comun unico)
open Finset
open scoped Classical
variable {s : Finset ℕ} {x y z n a b N K : ℕ}

theorem altura (g : Ruta x z n) (l : z+1<2^b*(x+1)) : n<4*b := by
  by_contra! u
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le u
  have h : 2^b*16384^(4*b+q) ≤ 19683^(4*b+q) := by
    rw [pow_add,pow_add 19683,pow_mul,pow_mul,←mul_assoc,←mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      (Nat.pow_le_pow_left (by decide) _)
  have v := (Nat.mul_le_mul_right (x+1) h).trans (escala g)
  rw [mul_comm (2^b),mul_assoc] at v
  exact l.not_ge (Nat.le_of_mul_le_mul_left v (by positivity))

theorem tramo (l : x≤K)
    (u : ∀ y∈s, y≤K ∧ 2^28*K+1<2^b*(y+1) ∧ Misma x y) : #s ≤ 4*b := by
  obtain ⟨z,f,p⟩ := final_comun l
  have h (y : s) : ∃ i : Fin (4*b), Ruta y.val z i.val := by
    obtain ⟨t,g,d⟩ := u _ y.property
    obtain ⟨m,r⟩ := p _ t d
    exact ⟨⟨m,altura r (by omega)⟩,r⟩
  choose F e using h
  have q : Function.Injective F := by
    intro v w a
    have k := e v
    rw [a] at k
    exact Subtype.ext (unico k (e w))
  simpa using Fintype.card_le_of_injective F q

theorem franja (l : x≤2^b*N)
    (u : ∀ y∈s, N<2^a*y ∧ y≤2^b*N ∧ Misma x y) : #s ≤ 4*(28+b+a) := by
  apply tramo l
  intro y t
  obtain ⟨d,h,g⟩ := u _ t
  refine ⟨h,?_,g⟩
  calc
    _ ≤ 2^28*(2^b*N)+2^28*2^b := Nat.add_le_add_left (by change 0<2^28*2^b;positivity) _
    _ = 2^28*2^b*(N+1) := by ring
    _ < 2^28*2^b*(2^a*(y+1)) :=
      Nat.mul_lt_mul_of_pos_left (by rw [Nat.mul_succ];have : 0<2^a := Nat.pow_pos (by decide);omega)
        (by positivity)
    _ = _ := by rw [pow_add,pow_add];ring

theorem minimo (w : ℕ) : ∃ m, m≤w ∧ Misma m w ∧ Minima m := by
  have h : ∃ m, Misma m w := ⟨w,refl w⟩
  have g := Nat.find_spec h
  exact ⟨_,Nat.find_min' h (refl w),g,
    fun y p=>Nat.find_min' h (transitiva (simetrica p) g)⟩

theorem reduccion {t : Finset ℕ} (u : ∀ w∈s, N<2^a*w ∧ w≤2^b*N)
    (v : ∀ x∈t, x≤2^b*N) (c : ∀ w∈s, ∃ x∈t, Misma x w) :
    #s≤#t*(4*(28+b+a)) := by
  let R := fun x=>s.filter (Misma x)
  have z : s ⊆ t.biUnion R := by
    intro w g
    obtain ⟨x,h,m⟩ := c _ g
    exact mem_biUnion.mpr ⟨x,h,mem_filter.mpr ⟨g,m⟩⟩
  apply ((card_le_card z).trans card_biUnion_le).trans
  rw [←sum_const_nat (s:=t) (f:=fun _=>4*(28+b+a)) (fun _ _=>rfl)]
  apply sum_le_sum
  intro x p
  apply franja (v _ p)
  intro w g
  obtain ⟨d,f⟩ := mem_filter.mp g
  exact ⟨(u _ d).1,(u _ d).2,f⟩

end CodexBUnaUvePorFecha
#print axioms CodexBUnaUvePorFecha.altura
#print axioms CodexBUnaUvePorFecha.franja
#print axioms CodexBUnaUvePorFecha.minimo
#print axioms CodexBUnaUvePorFecha.reduccion
