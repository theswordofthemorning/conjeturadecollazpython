import VicunasCoberturaUniversal
import VicunasCorte
import Mathlib.Data.Nat.Factorization.Basic

namespace VicunasMenores.Cobertura

private theorem paso_rampa (v : ℕ) (hv : 0 < v) :
    T (2*v-1) = 3*v-1 := by unfold T; split <;> omega

theorem sube_rampa (j u : ℕ) (hu : 0 < u) :
    I j (2^j*u-1) = 3^j*u-1 := by
  induction j generalizing u with
  | zero => simp [I]
  | succ j ih =>
    have hv : 0 < 2^j*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    simp only [I, pow_succ]
    rw [show 2^j*2*u = 2*(2^j*u) by ring, paso_rampa _ hv,
      show 3*(2^j*u) = 2^j*(3*u) by ring, ih _ (by omega)]
    congr 1; ring

def TestigoResidual : Prop :=
  ∀ k s d : ℕ, k%3=2 → 0<s → d%3≠0 → 4*k+1=3^s*d →
    ∃ a, 0<a ∧ a<2^(s+1)*d-1 ∧ ∃ i j, I i (9*k+2)=I j a

private theorem dos_pasos (v : ℕ) :
    I 2 (12*v+2) = 9*v+2 ∧ I 2 (4*v) = v ∧
    I 2 (12*v+8) = 3*v+2 ∧ I 2 (4*v+2) = 3*v+2 := by
  simp only [I,T]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

theorem criterio_umbral_residual :
    (∀ p, 0<p → Llega p) ↔ TestigoResidual := by
  constructor
  · intro todos k s d hk hs hd he
    have hdpos : 0<d := by omega
    have h4 : 4 ≤ 2^(s+1) := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
      simp only [pow_succ]; have := Nat.two_pow_pos l; omega
    have := Nat.mul_le_mul_right d h4
    obtain ⟨j,hj⟩ := todos (9*k+2) (by omega)
    exact ⟨1, by decide, by omega, j, 0, hj⟩
  · intro crit p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      by_cases base : p=1
      · exact ⟨0,base⟩
      by_cases restos : p%12=3 ∨ p%12=7
      · obtain ⟨s,d,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (n:=(p+1)/2) (by omega)
        obtain ⟨v,hv⟩ := odd
        have hd : 0<d := by omega
        have hs : 0<s := by
          by_contra! hn
          have : s=0 := by omega
          subst s; simp at eq; omega
        have hd3 : d%3≠0 := by
          intro bad
          have mul3 : (2^s*d)%3=0 := by simp [Nat.mul_mod,bad]
          omega
        let b := 3^s*d
        let x := 2^s*d-1
        have hx : 0<x ∧ x<p := by dsimp [x]; omega
        have px : p=2^(s+1)*d-1 := by
          rw [pow_succ, Nat.mul_right_comm, ← eq]; omega
        have subp : I (s+1) p = 3*b-1 := by
          rw [px, sube_rampa _ _ hd, pow_succ]; dsimp [b]; congr 1; ring
        have subx : I s x=b-1 := sube_rampa _ _ hd
        have hbodd : Odd b := Odd.mul (Odd.pow (by decide : Odd 3)) ⟨v,hv⟩
        obtain ⟨q,hq⟩ := hbodd
        let k := b/4
        by_cases uno : b%4=1
        · have forma : 4*k+1=b := by dsimp [k]; omega
          have hb3 : b%3=0 := by
            obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
            simp [b,hl,pow_succ,Nat.mul_mod]
          obtain ⟨a,ha,hap,i,j,cita⟩ := crit k s d (by omega) hs hd3 forma
          have llegada := (llega_iterado j a).mpr (ih a (by omega) ha)
          rw [← cita] at llegada
          apply (llega_iterado (s+1) p).mp
          rw [subp, show 3*b-1=12*k+2 by omega]
          apply (llega_iterado 2 _).mp
          rw [(dos_pasos k).1]
          exact (llega_iterado i _).mp llegada
        · have forma : b=4*k+3 := by dsimp [k]; omega
          have llegada := (llega_iterado s x).mpr (ih x hx.2 hx.1)
          rw [subx, show b-1=4*k+2 by omega] at llegada
          have comun := (llega_iterado 2 _).mpr llegada
          rw [(dos_pasos k).2.2.2] at comun
          apply (llega_iterado (s+1) p).mp
          rw [subp, show 3*b-1=12*k+8 by omega]
          apply (llega_iterado 2 _).mp
          rwa [(dos_pasos k).2.2.1]
      · obtain ⟨a,ha,hap,i,j,cita⟩ := visita_fuera p (by omega) (by omega) (by omega)
        apply (llega_iterado i p).mp
        rw [cita]
        exact (llega_iterado j a).mpr (ih a hap ha)

/-- Una rama entra después del primer paso de un origen divisible por tres. -/
theorem testigo_despues_del_multiplo (n : ℕ) :
    let p := 4374*n+273
    let a := 4096*n+255
    0<a ∧ a<p ∧ I 4 (I 8 a)=T p := by
  dsimp only
  have inicio : 4096*n+255 = 2^8*(16*n+1)-1 := by omega
  rw [inicio, sube_rampa 8 _ (by omega)]
  have par (v : ℕ) : T (2*v)=v := by unfold T; split <;> omega
  let v := 6561*n+410
  have cima : 3^8*(16*n+1)-1 = 2*(2*(2*(2*v))) := by dsimp [v]; omega
  rw [cima]
  simp only [I, par]
  dsimp [v]
  unfold T
  split <;> omega

/-- Diez pasos por la entrada par de T(p). -/
theorem testigo_diez_pasos (n : ℕ) :
    let p := 1458*n+273
    let a := 1024*n+191
    0<a ∧ a<p ∧ I 3 (I 6 a / 2)=T p ∧ I 6 a % 2=0 := by
  dsimp only
  have inicio : 1024*n+191 = 2^6*(16*n+3)-1 := by omega
  rw [inicio, sube_rampa _ _ (by omega)]
  let p := 1458*n+273
  have mitad : (3^6*(16*n+3)-1)/2 = 4*p+1 := by dsimp [p]; omega
  have impar : T (4*p+1) = 6*p+2 := by unfold T; split <;> omega
  have par : T (6*p+2) = 3*p+1 := by unfold T; split <;> omega
  rw [mitad]
  simp only [I, impar, par]
  dsimp [p]
  unfold T
  split_ifs <;> omega

set_option maxRecDepth 8192 in
/-- Trasladar la trayectoria de 27 conserva su palabra completa de paridades. -/
theorem traslado_desde_veintisiete (v : ℕ) :
    I 70 (27+2^70*v)=1+3^41*v := by
  have hi : I 70 27 = 1 := by decide
  have hs : S 70 27 = 41 := by decide
  simpa only [hi, hs] using (traslado 70 27 v).1

/-- Para s=1 el factor d llega al mismo sitio que el parámetro residual. -/
theorem testigo_factor_impar (q : ℕ) :
    let d := 187+2^15*q
    d < 4*d-1 ∧ I 15 d = I 13 (1262+2^13*(27*q)) := by
  dsimp only
  constructor
  · omega
  · rw [(traslado 15 187 q).1, (traslado 13 1262 (27*q)).1]
    have ha : I 15 187 = 38 := by decide
    have hb : I 13 1262 = 38 := by decide
    have hc : 3^(S 15 187) = 3^(S 13 1262)*27 := by decide
    rw [ha,hb,hc,Nat.mul_assoc]

/-- Una reunión que salta el sitio 9*a+2 entre a y 81*a+20. -/
theorem salto_dos_niveles (q : ℕ) :
    let a := 1823+2^12*q
    I 12 a = I 12 (81*a+20) := by
  dsimp only
  rw [show 81*(1823+2^12*q)+20 = 147683+2^12*(81*q) by ring]
  rw [(traslado 12 1823 q).1, (traslado 12 147683 (81*q)).1]
  have hv : I 12 1823 = I 12 147683 := by decide
  have hs : 3^(S 12 1823) = 3^(S 12 147683)*81 := by decide
  rw [hv,hs,Nat.mul_assoc]

private theorem concatenar_reloj (n k x : ℕ) :
    I (n+k) x = I k (I n x) ∧ S (n+k) x = S n x + S k (I n x) := by
  induction n generalizing x with
  | zero => simp [I, S]
  | succ n ih =>
    simp only [Nat.succ_add, I, S]
    obtain ⟨hi, hs⟩ := ih (T x)
    exact ⟨hi, by rw [hs, Nat.add_assoc]⟩

set_option maxRecDepth 8192 in
/-- Hay cita individual aunque la pendiente de clase falla para todo reloj. -/
theorem cita_sin_identidad_de_nivel :
    I 65 5 = I 65 47 ∧
    ∀ h, I h 5 = I h 47 → S h 5 ≠ S h 47 + 2 := by
  have cita : I 65 5 = I 65 47 := by decide
  have c₅ : S 65 5 = 32 := by decide
  have c₄₇ : S 65 47 = 38 := by decide
  refine ⟨cita, ?_⟩
  intro h igual pendiente
  have a := (concatenar_reloj h 65 5).2
  have b := (concatenar_reloj h 65 47).2
  have c := (concatenar_reloj 65 h 5).2
  have d := (concatenar_reloj 65 h 47).2
  rw [igual] at a
  rw [cita, c₅, Nat.add_comm 65 h] at c
  rw [c₄₇, Nat.add_comm 65 h] at d
  omega

/-- El origen superior 2P+1 comparte el sitio residual para todo s. -/
theorem origen_superior_residual (s d k : ℕ) (hd : 0<d)
    (forma : 3^s*d=4*k+1) :
    I 2 (I (s+2) (2^(s+2)*d-1)) = 9*k+2 := by
  rw [sube_rampa _ _ hd]
  have cima : 3^(s+2)*d-1=36*k+8 := by
    rw [pow_add, Nat.mul_right_comm, forma]; omega
  rw [cima]
  have h₁ : T (36*k+8)=18*k+4 := by unfold T; split <;> omega
  have h₂ : T (18*k+4)=9*k+2 := by unfold T; split <;> omega
  simp only [I,h₁,h₂]

theorem testigo_por_origen_superior (n : ℕ) :
    let p := 162*n+141
    let a := 128*n+111
    a<p ∧ I 1 (I 4 a)=2*p+1 := by
  dsimp only
  constructor
  · omega
  · rw [show 128*n+111=2^4*(8*n+7)-1 by omega, sube_rampa _ _ (by omega)]
    simp only [I,T]
    split <;> omega

/-- Comparación exacta sin cocientes para una rama impar de longitud j. -/
theorem corte_rama_impar (L b s j d c z q : ℕ) (hd : 0<d) (hq : 0<q)
    (sitio : 2^L*(z+1)=3^b*d+c) (rama : z+1=3^j*q) :
    I j (2^j*q-1)=z ∧
    (2^j*q-1 < 2^(s+1)*d-1 ↔
      2^j*(3^b*d+c) < (2^L*3^j)*(2^(s+1)*d)) := by
  constructor
  · rw [sube_rampa _ _ hq, ← rama]; omega
  · rw [← sitio, rama, show 2^j*(2^L*(3^j*q))=(2^L*3^j)*(2^j*q) by ring]
    have hfactor : 0 < 2^L*3^j := by positivity
    rw [Nat.mul_lt_mul_left hfactor]
    have h₁ : 0 < 2^j*q := by positivity
    have h₂ : 0 < 2^(s+1)*d := by positivity
    omega

/-- Invariantes enteros del aditivo en cada prefijo físico desde y. -/
theorem estado_aditivo (s d y h : ℕ) (residual : 4*(y+1)=3^(s+2)*d+3) :
    ∃ L b c e : ℕ, 0<b ∧ L+s+1=b+e+1 ∧
      2^L*(I h y+1)=3^b*d+c ∧
      c+2^L≤2^e*3^b ∧ 2*2^L≤2^e*3^b := by
  induction h with
  | zero =>
    have hp : 0<3^s := by positivity
    refine ⟨2,s+2,3,0,by omega,by omega, residual, ?_, ?_⟩ <;>
      simp only [pow_zero, one_mul, pow_add] <;> norm_num <;> omega
  | succ h ih =>
    obtain ⟨L,b,c,e,hb,orden,sitio,cota,doble⟩ := ih
    rw [(concatenar_reloj h 1 y).1]
    let z := I h y
    by_cases par : z%2=0
    · refine ⟨L+1,b,c+2^L,e+1,hb,by omega,?_,?_,?_⟩
      · have paso : 2*(T z+1)=z+1+1 := by simp [T,par]; omega
        change 2^(L+1)*(T z+1)=_
        rw [pow_succ,Nat.mul_assoc,paso,Nat.mul_add]
        change 2^L*(z+1)=_ at sitio
        rw [sitio]; ring
      · simp only [pow_succ]; nlinarith
      · simp only [pow_succ]; nlinarith
    · refine ⟨L+1,b+1,3*c,e,by omega,by omega,?_,?_,?_⟩
      · have paso : 2*(T z+1)=3*(z+1) := by simp [T,par]; omega
        change 2^(L+1)*(T z+1)=_
        rw [pow_succ,Nat.mul_assoc,paso,show 2^L*(3*(z+1))=3*(2^L*(z+1)) by ring]
        change 2^L*(z+1)=_ at sitio
        rw [sitio,pow_succ]; ring
      · simp only [pow_succ, ← Nat.mul_assoc]; omega
      · simp only [pow_succ, ← Nat.mul_assoc]; omega

/-- Si el aditivo contiene toda la potencia ternaria, b pasos bastan. -/
theorem testigo_por_saturacion (L b s e c d z : ℕ) (hd : 0<d) (hb : 0<b)
    (orden : L+s+1=b+e+1) (sitio : 2^L*(z+1)=3^b*d+c)
    (cota : c+2^L≤2^e*3^b) (divide : 3^b ∣ c) :
    ∃ x, 0<x ∧ x<2^(s+1)*d-1 ∧ I b x=z := by
  have cop := Nat.Coprime.pow b L (by decide : Nat.Coprime 3 2)
  obtain ⟨q,rama⟩ := cop.dvd_of_dvd_mul_left
    (show 3^b ∣ 2^L*(z+1) by rw [sitio]; exact Nat.dvd_add (Nat.dvd_mul_right _ _) divide)
  have hq : 0<q := by by_contra! hn; simp [show q=0 by omega] at rama
  obtain ⟨llegada,corte⟩ := corte_rama_impar L b s b d c z q hd hq sitio rama
  have hb2 : 2≤2^b := by
    cases b with
    | zero => omega
    | succ b => rw [pow_succ]; have := Nat.two_pow_pos b; omega
  refine ⟨2^b*q-1, by have := Nat.mul_le_mul_left (2^b) (show 1≤q by omega); omega, corte.mpr ?_, llegada⟩
  have reloj : 2^L*2^(s+1)=2^b*2^e*2 := by
    rw [← pow_add, ← pow_add, ← pow_succ]; congr 1
  have menor : c<2^e*3^b := by have := Nat.two_pow_pos L; omega
  have he : 1≤2^e := Nat.two_pow_pos e
  have hd1 := Nat.mul_le_mul_right (3^b*d) he
  have hd2 := Nat.mul_le_mul_left (2^e*3^b) (show 1≤d by omega)
  calc
    2^b*(3^b*d+c) < 2^b*(2^e*3^b*d*2) := by
      apply (Nat.mul_lt_mul_left (Nat.two_pow_pos b)).mpr
      nlinarith
    _ = (2^L*3^b)*(2^(s+1)*d) := by
      calc
        _ = (2^b*2^e*2)*(3^b*d) := by ring
        _ = _ := by rw [← reloj]; ring

set_option maxRecDepth 8192 in
/-- Levanta el descenso de 47 a 23 incluso donde falla la saturación. -/
theorem descenso_tras_cincuenta_y_cinco (q : ℕ) :
    I 55 (47+2^55*(27*q)) < 27+2^59*q := by
  rw [(traslado 55 47 (27*q)).1]
  have sitio : I 55 47 = 23 := by decide
  have cuenta : S 55 47 = 34 := by decide
  rw [sitio,cuenta]
  omega

end VicunasMenores.Cobertura

#print axioms VicunasMenores.Cobertura.criterio_umbral_residual

#print axioms VicunasMenores.Cobertura.testigo_despues_del_multiplo

#print axioms VicunasMenores.Cobertura.testigo_diez_pasos

#print axioms VicunasMenores.Cobertura.traslado_desde_veintisiete

#print axioms VicunasMenores.Cobertura.testigo_factor_impar

#print axioms VicunasMenores.Cobertura.salto_dos_niveles

#print axioms VicunasMenores.Cobertura.cita_sin_identidad_de_nivel

#print axioms VicunasMenores.Cobertura.origen_superior_residual
#print axioms VicunasMenores.Cobertura.testigo_por_origen_superior

#print axioms VicunasMenores.Cobertura.corte_rama_impar

#print axioms VicunasMenores.Cobertura.estado_aditivo
#print axioms VicunasMenores.Cobertura.testigo_por_saturacion

#print axioms VicunasMenores.Cobertura.descenso_tras_cincuenta_y_cinco
