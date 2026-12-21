import DosMarcas

/-! Se fija la llegada racional generada desde -1 por la palabra
artificial. La entrada de la palabra competidora es un entero. -/
namespace TramoFinal
variable {u v p t : Pal} {z h : ℤ} {a b : ℕ}

def valor (v : Pal) (z : ℤ) : ℤ := 3^unos v * (z+1) + aporte v

def numerador (i : Bool) (z : ℤ) : ℤ := if i then 3*(z+1) else z+2

theorem primer_paso (i : Bool) (v : Pal) (z : ℤ) :
    valor (i::v) z = 3^unos v * numerador i z + 2*aporte v := by
  cases i <;> simp [valor,unos,aporte,numerador,pow_succ] <;> ring

theorem mitad {i : Bool} (he : valor (i::v) z = 2*h) :
    numerador i z % 2 = 0 := by
  rw [primer_paso] at he
  have hu : (3:ℤ)^unos v % 2 = 1 := by
    have hw : (3:ℕ)^unos v % 2 = 1 := by rw [Nat.pow_mod]; simp
    exact_mod_cast hw
  have hd : (3^unos v * numerador i z) % 2 = 0 := by omega
  rw [Int.mul_emod,hu,one_mul,Int.emod_emod] at hd
  exact hd

theorem recorta {i : Bool} (he : valor (i::v) z = 2*h) (hz : z < 0) :
    ∃ r : ℤ, r < 0 ∧ valor v r = h := by
  have hd := mitad he
  let r := numerador i z / 2 - 1
  have hr : numerador i z = 2*(r+1) := by unfold r; omega
  refine ⟨r,?_,?_⟩
  · cases i <;> simp only [numerador,Bool.false_eq_true,ite_false,ite_true] at hr <;> omega
  · rw [primer_paso,hr] at he
    unfold valor
    apply Int.eq_of_mul_eq_mul_left (by decide : (2:ℤ) ≠ 0)
    rw [←he]
    ring

theorem conserva_negativo (he : valor (p++v) z = 2^p.length*h) (hz : z < 0) :
    ∃ r : ℤ, r < 0 ∧ valor v r = h := by
  induction p generalizing z with
  | nil => exact ⟨z,hz,by simpa using he⟩
  | cons i p ih =>
    rw [List.cons_append,List.length_cons,pow_succ',mul_assoc] at he
    obtain ⟨r,hr,d⟩ := recorta he hz
    exact ih d hr

theorem reconstruye (ha : espera u ≤ a) (hb : 3*ceros u ≤ b)
    (hl : (marcas a b u).length = v.length)
    (he : valor (p++v) z = 2^p.length*aporte (marcas a b u)) (hz : z < 0) :
    ∃ r : Pal, p++v = r++u := by
  obtain ⟨s,hs,d⟩ := conserva_negativo he hz
  have f : aporte (marcas a b u) + 3^unos v * (-1-s).toNat = aporte v := by
    have e : ((-1-s).toNat : ℤ) = -1-s := Int.toNat_of_nonneg (by omega)
    apply Int.ofNat_inj.mp
    push_cast
    rw [e,←d]
    unfold valor
    ring
  obtain ⟨q,_,hq⟩ := distingue ha hb hl f
  exact ⟨p++q++(false :: I b), by rw [hq]; simp⟩

theorem omite (ha : espera u ≤ a) (hb : 3*ceros u ≤ b)
    (hl : (marcas a b u).length = v.length)
    (he : valor (true::p++v) z = 2^(p.length+1)*aporte (marcas a b u))
    (ho : ¬∃ r : Pal, true::p++v = r++u) :
    0 < z ∧ 3^unos (true::p++v)*z < 2^(p.length+1)*aporte (marcas a b u) := by
  have hn : 0 ≤ z := by
    by_contra! h
    exact ho (reconstruye (p:=true::p) ha hb hl he h)
  have e := he
  rw [List.cons_append,pow_succ',mul_assoc] at e
  have d := mitad e
  simp only [numerador,ite_true] at d
  refine ⟨by omega,?_⟩
  rw [←he,valor,mul_add,mul_one]
  have : 0 < (3:ℤ)^unos (true::p++v) := by positivity
  omega

end TramoFinal

#print axioms TramoFinal.mitad
#print axioms TramoFinal.conserva_negativo
#print axioms TramoFinal.reconstruye
#print axioms TramoFinal.omite
