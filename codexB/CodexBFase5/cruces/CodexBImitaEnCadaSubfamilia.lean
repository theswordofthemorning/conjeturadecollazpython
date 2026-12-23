import CodexBTreceBitsParaEntrar

/- Codex B · R218. El ascenso aparente arbitrario de la red
   reducida se produce en cada padre y en cada progresión del
   árbol binario y ternario. Se da la fecha exacta de entrada
   en la primera clase elegida. -/
namespace CodexBImitaEnCadaSubfamilia
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAntesDeDosImpares (valor)
open CodexBDocePuentes (Puente sitio)
open CodexBCadaValleDesdeTodos (Nodo)
open CodexBCuatroClasesQueImitan (Cuatro Cadena palabra recorre)
open CodexBTreceBitsParaEntrar (tramo sub carga valle cuatro)
open IgualdadIdentitaria (Identicos identicos_trans)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x r a b s v J H m n : ℕ} {c K : ℕ → ℕ}
set_option maxHeartbeats 1950000

def Presenta (w J b v n : ℕ) (c K : ℕ → ℕ) := ∃ z : ℕ → ℕ,
  Cuatro (z 0) ∧ z 0≡b [MOD 72] ∧ Puente (sitio (iterar J w)) (z 0) ∧
  iterar (J+8) w=valor (z 0) ∧ Cadena v c K z n

theorem identidad (h : Presenta x J b v n c K) : Identicos x (valor v) := by
  obtain ⟨z,_,_,_,e,g⟩ := h
  exact identicos_trans ((CodexBIdentidad.shortcut ..).mpr ⟨J+8,0,by rw [e,iterar]⟩)
    (CodexBDocePuentes.transfiere (recorre g))

theorem general (h : Cuatro b) (x J H : ℕ) :
    ∃ u<8192, ∀ B n v, Nodo v → ∀ c K : ℕ → ℕ, (∀ i<n, Cuatro (c i)) →
    ∃ t>B, Presenta (tramo x J H u t) J b v n c K := by
  obtain ⟨u,l,s,p,d,f⟩ := cuatro h x J H
  refine ⟨u,l,fun B n v g c K a=>?_⟩
  let h₀ := carga x J H+4
  obtain ⟨z,k,e,j⟩ := palabra p.1 g h₀ (s+72*3^h₀*B) n c K a
  obtain ⟨t,q⟩ := (Nat.modEq_iff_dvd' (by omega : s≤z 0)).mp e.symm
  have r : z 0=valle s (carga x J H) t := by
    change z 0=s+72*3^h₀*t
    omega
  have t₀ : B<t := Nat.lt_of_mul_lt_mul_left (by omega : 72*3^h₀*B < 72*3^h₀*t)
  obtain ⟨a₀,b₀,c₀,_⟩ := f t
  exact ⟨t,t₀,z,by rw [r];exact a₀,(e.of_dvd (dvd_mul_right _ _)).trans d,
    by rw [r];exact b₀,by rw [r];exact c₀,j⟩

def indice (a d h t : ℕ) := a+2^d*3^h*t

theorem escala (r a d h u t : ℕ) :
    tramo (r+589824*a) (16+d) (2+h) u t=
    r+589824*indice a d h (u+8192*t) := by
  unfold tramo sub indice
  rw [pow_add,pow_add]
  ring

theorem subfamilia (h : Cuatro b) (r a d q : ℕ) :
    ∃ u<8192, ∀ B n v, Nodo v → ∀ c K : ℕ → ℕ, (∀ i<n, Cuatro (c i)) →
    ∃ t>B, Presenta (r+589824*indice a d q (u+8192*t)) (16+d) b v n c K := by
  obtain ⟨u,l,f⟩ := general h (r+589824*a) (16+d) (2+q)
  refine ⟨u,l,fun B n v g c K p=>?_⟩
  obtain ⟨t,k,e⟩ := f B n v g c K p
  exact ⟨t,k,by rw [←escala];exact e⟩

theorem padre (h : Cuatro b) (r : ℕ) :
    ∃ u<8192, ∀ B n, ∀ c K : ℕ → ℕ, (∀ i<n, Cuatro (c i)) →
    ∃ t>B, Presenta (r+589824*(u+8192*t)) 16 b 0 n c K ∧
      Identicos (r+589824*(u+8192*t)) 1 := by
  obtain ⟨u,l,f⟩ := subfamilia h r 0 0 0
  refine ⟨u,l,fun B n c K p=>?_⟩
  obtain ⟨t,k,e⟩ := f B n 0 (.inl rfl) c K p
  simp only [indice,pow_zero,mul_one,one_mul,zero_add,add_zero] at e
  exact ⟨t,k,e,identidad e⟩

end CodexBImitaEnCadaSubfamilia
#print axioms CodexBImitaEnCadaSubfamilia.identidad
#print axioms CodexBImitaEnCadaSubfamilia.general
#print axioms CodexBImitaEnCadaSubfamilia.escala
#print axioms CodexBImitaEnCadaSubfamilia.subfamilia
#print axioms CodexBImitaEnCadaSubfamilia.padre
