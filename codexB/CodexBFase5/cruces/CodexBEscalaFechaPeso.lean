import CodexBCruceDescenso
import CodexBUmbralEncuentro

/- Codex B · De la primera fecha clásica de descenso a las dos
   coordenadas naturales, medidas en unidades de log(4/3). -/
namespace CodexBEscalaFechaPeso
open Filter Topology Real Salidas Reinicios CodexBUmbralEncuentro CodexBCruceDescenso
noncomputable section
variable {x z t d : ℕ} {ε X E α β A B R S U : ℝ}

def escala := log (4/3)

theorem valor : escala=2*log 2-log 3 := by
  unfold escala
  rw [log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,log_pow]
  norm_num

theorem pos : 0<escala := log_pos (by norm_num)
theorem corta : escala≤1 := (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)).trans (by norm_num)

theorem algebra (v : 0<β) (a : |A|≤β) (b : |B|≤β)
    (u : |R|≤2*E) (w : |S|≤12*E) (t : β*U=A*R+B*S) : |U|≤14*E := by
  apply le_of_mul_le_mul_left _ v
  rw [←abs_of_pos v,←abs_mul,t]
  calc
    _ ≤ |A*R|+|B*S| := abs_add_le _ _
    _ ≤ β*(2*E)+β*(12*E) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul a u (abs_nonneg _) v.le) (mul_le_mul b w (abs_nonneg _) v.le)
    _ = _ := by rw [abs_of_pos v];ring

theorem dos {d w : ℝ} (r : |d*log 2-w*log 3-X|≤2*E)
    (s : |escala*(d+w)-3*X|≤12*E) :
    |escala*d-2*X|≤14*E ∧ |escala*w-X|≤14*E := by
  have l : 0<log 2 := log_pos (by norm_num)
  have u : 0<log 3 := log_pos (by norm_num)
  have v : 0<log 2+log 3 := by linarith
  have k : |escala|≤log 2+log 3 := by
    rw [abs_of_pos pos,valor]
    have := log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤3)
    linarith
  constructor
  · apply algebra v k (show |log 3|≤log 2+log 3 by rw [abs_of_pos u];linarith) r s
    rw [valor];ring
  apply algebra v (show |(-escala)|≤log 2+log 3 by rwa [abs_neg])
    (show |log 2|≤log 2+log 3 by rw [abs_of_pos l];linarith) r s
  rw [valor];ring

def Buena (z : ℕ) (ε : ℝ) (x : ℕ) :=
  0<x ∧ ∃ t, 0<collatz^[t] x ∧ (collatz^[t] x:ℝ)<umbral z ε x ∧
    (∀ i<t, umbral z ε x≤(collatz^[i] x:ℝ)) ∧
    |escala/3*t-(log x-log (umbral z ε x))|≤ε*log x+1

theorem primera (v : 0<ε) (g : 928≤ε*log x) (h : Buena z ε x) :
    ∃ d, 0 < iterar d x ∧ (iterar d x:ℝ)<umbral z ε x ∧
    (∀ i<d, umbral z ε x≤(iterar i x:ℝ)) ∧
    |escala*d-2*log x|≤14*(ε*log x) ∧ |escala*peso d x-log x|≤14*(ε*log x) := by
  obtain ⟨p,t,u,q,b,f⟩ := h
  obtain ⟨j,w,l,k⟩ := baja t q b
  rw [←l] at q u
  refine ⟨j,u,q,?_,?_⟩
  · intro i v
    have z1 : i+peso i x<t := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le v.le
      rw [Cota.sumaPeso] at w
      omega
    have a := b _ z1
    rwa [CodexBCruceDescenso.mapa] at a
  have a := logaritmo p k
  have r := (antes q).1
  have y := log_natCast_nonneg (iterar j x)
  have i := log_le_self (Nat.cast_nonneg (iterar j x))
  have s : 1≤umbral z ε x := le_trans (by exact_mod_cast u : (1:ℝ) ≤ iterar j x) q.le
  have o := log_nonneg s
  have m := log_le_self (zero_le_one.trans s)
  have n := bajo z x v
  apply dos
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [←w,Nat.cast_add] at f
  have := abs_le.mp f
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem resuelve (v : 0<ε) (g : 928≤ε*log x) (h : Buena z ε x) :
    ∃ d, 0 < iterar d x ∧ (iterar d x:ℝ)<umbral z ε x ∧
    |escala*d-2*log x|≤14*(ε*log x) ∧ |escala*peso d x-log x|≤14*(ε*log x) := by
  obtain ⟨d,a,b,_,t⟩ := primera v g h
  exact ⟨d,a,b,t⟩

theorem densidad (z : ℕ) (v : 0<ε) :
    Tendsto (CodexBMediaComun.media (Buena z ε)) atTop (𝓝 1) := by
  classical
  have t := CollatzLocal.first_descent _ (crece z v)
    (Eventually.of_forall fun i=>min_le_left _ _) ε v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i h
    obtain ⟨a,p,k,j,b,c,f,_⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨a,p,k,j,b,c,f⟩
  filter_upwards [eventually_ge_atTop 1] with n p
  exact (div_le_one (by exact_mod_cast p : (0:ℝ)<n)).mpr
    (by exact_mod_cast CodexBPeriodicas.menor _ _)

end
end CodexBEscalaFechaPeso
#print axioms CodexBEscalaFechaPeso.dos
#print axioms CodexBEscalaFechaPeso.primera
#print axioms CodexBEscalaFechaPeso.resuelve
#print axioms CodexBEscalaFechaPeso.densidad
