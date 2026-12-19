import BandaLista

/-! Se separan tres partes de la lectura. El primer tramo reduce la
  probabilidad de conservar más de dos estados y controla la masa. El
  segundo deja que la masa olvide el pasado cuando quedan dos. En el
  tercero se cobra una sola vez el coste total de las visitas. -/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}
variable {b J e h : ℕ}

def porVisita (b : ℕ) := 52*(1+(b:ℝ))^2*(centro+8100)

theorem porVisita_pos (b : ℕ) : 0 < porVisita b := by
  have := centro_pos
  unfold porVisita
  positivity

theorem para_dos (b J : ℕ) (hv : Valid A x) (ha : A.card ≤ 2) :
    ventana b J A 0 ≤ porVisita b*(1+mass A x) := by
  have h1 := masa_pos A x
  have h2 := centro_pos
  have h3 : (A.card:ℝ)≤2 := by exact_mod_cast ha
  have h4 := Nat.cast_nonneg (α:=ℝ) b
  have h : centro+8100+2*mass A x+b ≤ (1+(b:ℝ))*(centro+8100)*(1+mass A x) := by
    linarith only [h1,h2,h4,mul_nonneg h4 h2,mul_nonneg h4 h1,mul_nonneg h2 h1,
      mul_nonneg (mul_nonneg h4 h2) h1]
  have he : (1:ℝ)+12*b ≤ 13*(1+b) := by linarith only [h4]
  refine (precio_ventana b J hv).trans ?_
  exact (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) h3 2) he
    (by positivity) (by positivity)) h (by positivity) (by positivity)).trans_eq
    (by unfold porVisita; ring)

theorem posterga (b J t : ℕ) (hv : Valid A x) (ha : A.card ≤ 2) :
    ventana b J A t ≤ porVisita b*(101+0.98^t*(mass A x-100)) := by
  induction t generalizing A x with
  | zero => simpa only [pow_zero,one_mul,show 101+(mass A x-100)=1+mass A x by ring]
      using para_dos b J hv ha
  | succ k ih =>
    have h (i : ℕ) := ih (valid_push hv i) ((push_card A i).trans ha)
    have hu : (mass (push A 0) (root x 0)+mass (push A 1) (root x 1))/2 ≤
        0.98*mass A x+2 := by
      have hc : (A.card:ℝ) ≤ 2 := by exact_mod_cast ha
      linarith only [mass_fair hv,masa_pos A x,hc]
    have hd := mul_le_mul_of_nonneg_left hu
      (show 0≤porVisita b*0.98^k by have := porVisita_pos b; positivity)
    rw [pow_succ]
    linarith only [corre b J A k,h 0,h 1,hd]

theorem termina (b J t : ℕ) (ha : A.card ≤ 1) :
    ventana b J A t = 0 := by
  have he (k u : ℕ) : ¬ visita b (A.image (walk k u)) := by
    rintro ⟨p,hp,q,hq,hd,_⟩
    exact hd (card_le_one.mp (card_image_le.trans ha) p hp q hq)
  simp [ventana,prob,media,marcaLista,he]

theorem sin_prefijo (b J t : ℕ) (hv : Valid A x) :
    ventana b J A t ≤ J*mu 2 A 0+porVisita b*(101*mu 1 A 0+0.98^t*mass A x) := by
  have hd := porVisita_pos b
  have hm := masa_pos A x
  by_cases h : A.card ≤ 1
  · rw [termina _ _ _ h]
    have := mu_pos 2 A 0
    have := mu_pos 1 A 0
    positivity
  by_cases hh : A.card ≤ 2
  · rw [en_cero,en_cero,ite_eq_left hh,ite_eq_right h,mul_zero,zero_add,mul_one]
    refine (posterga b J t hv hh).trans ?_
    gcongr
    linarith
  have := mu_pos 1 A 0
  rw [en_cero 2,ite_eq_right hh,mul_one]
  exact (ventana_le ..).trans (le_add_of_nonneg_right (by positivity))

theorem con_prefijo (b J t : ℕ) (hv : Altas N k A x) :
    ventana b J A (k+t) ≤ J*mu 2 A k+
      porVisita b*(101*mu 1 A k+0.98^t*(0.98^k*mass A x+ingreso N k)) := by
  induction k generalizing A x with
  | zero => simpa [ingreso] using sin_prefijo b J t hv.valida
  | succ k ih =>
    have ha := add_le_add (ih (hv.avanza 0)) (ih (hv.avanza 1))
    have hb := mul_le_mul_of_nonneg_left (contraccion hv).1
      (show 0 ≤ porVisita b*0.98^t*0.98^k by have := porVisita_pos b; positivity)
    rw [Nat.succ_add,ingreso_paso,pow_succ]
    linarith only [ha,hb,corre b J A (k+t),
      congrArg (fun y : ℝ => J*y) (paso 2 A k),
      congrArg (fun y : ℝ => porVisita b*y) (paso 1 A k)]

theorem con_tres (b J t : ℕ) (hv : Altas N k A x) :
    ventana b J A (k+t) ≤ J*mu 2 A k+
      porVisita b*(101*mu 1 A k+0.98^t*(mass A x+50*2^21*(N:ℝ))) := by
  have hl : ingreso N k ≤ 50*2^21*(N:ℝ) := by
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have hm := mul_le_of_le_one_left (masa_pos A x)
    (pow_le_one₀ (by norm_num : (0:ℝ)≤0.98) (by norm_num) (n:=k))
  have := porVisita_pos b
  refine (con_prefijo b J t hv).trans ?_
  gcongr

end
#print axioms para_dos
#print axioms posterga
#print axioms termina
#print axioms sin_prefijo
#print axioms con_prefijo
#print axioms con_tres
end Listas
