import CodexBAvocetasCuantasPosicionesTieneCadaParte

/- Codex B · R1015 · Avocetas. Hay doce posiciones y una más por cada par de alturas redondeando hacia arriba. Se cuentan índices positivos estrictamente por debajo de la potencia de dos. -/
namespace CodexBAvocetasDoceMasLaMitad
variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open Finset
open CodexBAvocetasUnImparCadaDosPisos (Bajo cuadrado)
open CodexBAvocetasLasDocePosiciones (Seis)
open CodexBAvocetasTodasLasPosiciones (Fuera Resto posicion)
open CodexBAvocetasCuantasPosicionesTieneCadaParte (bajos lista cuenta seis incluye cantidad)

def excepciones (d : ℕ) := bajos ((d-1)/2) ∪ (seis (2^d) ∪ seis (2^(d-1)))

theorem cotas (v : 7≤d) : 64≤2^(d-1) ∧ 2^d=2^(d-1)*2 := by
  have g : 2^6≤2^(d-1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨g,by rw [←pow_succ,show d-1+1=d by omega]⟩

theorem alturas (v : 7≤d) (e : k=(d-1)/2) :
    64≤4^k ∧ (2^(d-1)=4^k ∨ 2^(d-1)=2*4^k) := by
  have g : 4^3≤4^k := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨g,?_⟩
  rcases show d-1=2*k ∨ d-1=2*k+1 by omega with h|h
  · exact .inl (by rw [h,cuadrado])
  exact .inr (by rw [h,pow_succ,cuadrado,mul_comm])

theorem donde (h : i∈bajos k) : 4^k≤ i ∧ 3*i≤4*4^k := by
  obtain ⟨r,t,a⟩ := lista.mp h
  rw [pow_succ] at a
  have b := Nat.pow_le_pow_right (by decide : 0<4) t
  have q : 0<4^r := by positivity
  omega

theorem rango (h : i∈seis n) (v : 16≤n) : i<n ∧ n≤ i+16 := by
  have l := (incluye v).mp h
  unfold Seis at l
  omega

theorem no_se_cruzan (v : 7≤d) :
    Disjoint (bajos ((d-1)/2)) (seis (2^d) ∪ seis (2^(d-1))) := by
  obtain ⟨p,t⟩ := cotas v
  obtain ⟨a,b⟩ := alturas v rfl
  refine disjoint_left.mpr (fun i h s=>?_)
  have q := donde h
  rcases mem_union.mp s with l|l <;> have := rango l (by omega) <;> omega

theorem doce (v : 7≤d) : (excepciones d).card=12+(d+1)/2 := by
  obtain ⟨p,t⟩ := cotas v
  have a : Disjoint (seis (2^d)) (seis (2^(d-1))) := by
    refine disjoint_left.mpr (fun i h l=>?_)
    have q := rango h (by omega)
    have r := rango l (by omega)
    omega
  rw [excepciones,card_union_of_disjoint (no_se_cruzan v),cuenta,
    card_union_of_disjoint a,cantidad (by omega),cantidad (by omega)]
  omega

theorem cuales (v : 7≤d) : i∈excepciones d ↔ Fuera d i := by
  obtain ⟨p,t⟩ := cotas v
  rw [posicion d i v,excepciones,mem_union,mem_union,lista,incluye (by omega),
    incluye (by omega),Resto]

theorem interior (v : 7≤d) (h : i∈excepciones d) : 0 < i ∧ i < 2^d := by
  obtain ⟨p,t⟩ := cotas v
  obtain ⟨a,b⟩ := alturas v rfl
  simp only [excepciones,mem_union] at h
  rcases h with h|h|h
  · have := donde h;omega
  · have := rango h (by omega);omega
  have := rango h (by omega);omega

end CodexBAvocetasDoceMasLaMitad
#print axioms CodexBAvocetasDoceMasLaMitad.cotas
#print axioms CodexBAvocetasDoceMasLaMitad.alturas
#print axioms CodexBAvocetasDoceMasLaMitad.donde
#print axioms CodexBAvocetasDoceMasLaMitad.rango
#print axioms CodexBAvocetasDoceMasLaMitad.no_se_cruzan
#print axioms CodexBAvocetasDoceMasLaMitad.doce
#print axioms CodexBAvocetasDoceMasLaMitad.cuales
#print axioms CodexBAvocetasDoceMasLaMitad.interior
