/- Del determinante exacto a una pérdida que depende del número
   de impares del hueco. -/
import PotenciaUnion
namespace Camaleonas.Uniones
open OAI.NumberTheory.ABC Real Salidas TresUnos PasoGiro
variable {x h r g j s p N n H c : ℕ} {K δ : ℝ}

def Palabras (x h r g j s : ℕ) : Prop :=
  Tramo x h r ∧ Tramo (iterar g (iterar (h+r) x)) j s

def total (h r g j s : ℕ) := h+r+g+(j+s)

def Exacta (δ K : ℝ) := ∀ x h r g j s : ℕ, Palabras x h r g j s →
    (2:ℝ)^((1-δ)*total h r g j s) ≤
      K*3^(h+j)*(x+1)*↑(max 1 (enlace h r g j x).natAbs)

def Dos (δ K : ℝ) := ∀ x h r g j s : ℕ, Palabras x h r g j s →
    (2:ℝ)^((↑(h+r+(j+s):ℕ):ℝ)-δ*total h r g j s) ≤
      K*3^(2*(h+j))*(x+1)*(3/2)^peso g (iterar (h+r) x)

theorem exacta (hABC : Conjecture) (he : 0<δ) : ∃ K : ℝ, 1≤K ∧ Exacta δ K := by
  obtain ⟨M,hm,hp⟩ := hABC (δ/16) (by positivity)
  refine ⟨max 1 (6*M),le_max_left _ _,?_⟩
  rintro x h r g j s ⟨ha,hb⟩
  obtain ⟨i,u,v,hd⟩ := datos ha hb
  let K := max 1 (6*M)
  have hk : 1≤K := le_max_left _ _
  have hK : 0<K := by linarith
  have hh := potencia (n:=h+r) (N:=total h r g j s) hd.suma (by unfold total; omega)
    (by have := hd.antes; unfold total; omega) hd.positivos.1 hd.positivos.2 he hp hm hk (le_max_right _ _)
  have ht : (↑(2^(h+r)*u:ℕ):ℝ) ≤ 3^(h+j)*(x+1:ℝ) := by exact_mod_cast hd.izquierda
  refine hh.trans ?_
  rw [mul_assoc (max 1 (6*M)) ((3:ℝ)^(h+j))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hK.le) (by positivity)

theorem cancelar (hK : 0<K) (hu : (2:ℝ)^((1-δ)*N)≤K*3^H*(x+1)*↑(max 1 c))
    (hc : c≤3*3^H*escala g p) (hn : N=n+g) (hp : p≤g) :
    (2:ℝ)^((n:ℝ)-δ*N) ≤ (3*K)*3^(2*H)*(x+1)*(3/2)^p := by
  have hv : (↑(max 1 c):ℝ)≤3*3^H*↑(escala g p) := by
    exact_mod_cast max_le (show 0<3*3^H*escala g p by unfold escala; positivity) hc
  have ht : (2:ℝ)^p*↑(escala g p)=2^g*3^p := by
    unfold escala
    push_cast
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hp]
  apply le_of_mul_le_mul_right _ (by positivity : 0<(2:ℝ)^g)
  have hr : (2:ℝ)^((n:ℝ)-δ*N)*2^g=2^((1-δ)*N) := by
    rw [←Real.rpow_natCast (2:ℝ) g,←Real.rpow_add (by norm_num)]
    congr 1; rw [hn]; push_cast; ring
  rw [hr]
  refine hu.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_)
  rw [div_pow, mul_comm 2 H, pow_mul]
  exact le_of_eq (by field_simp; linarith only [ht])

theorem dos (hABC : Conjecture) (he : 0<δ) : ∃ K : ℝ, 0<K ∧ Dos δ K := by
  obtain ⟨K,hK,hh⟩ := exacta hABC he
  have hv : 0<K := by linarith
  refine ⟨3*K,by positivity,?_⟩
  intro x h r g j s ha
  exact cancelar hv (hh _ _ _ _ _ _ ha) (enlace_corto _ _ _ _ _)
    (by unfold total; omega) (longitud_peso _ _)

#print axioms exacta
#print axioms cancelar
#print axioms dos
end Camaleonas.Uniones
