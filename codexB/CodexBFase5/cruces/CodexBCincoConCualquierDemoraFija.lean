import CodexBIgualdadEnElGrupoMenor

/- Codex B · R257. Ni siquiera una regla sobre el entero
   completo permite recuperar las b letras, con márgenes
   fijos antes y después, emitiendo 4^b marcas posibles por
   bloque. Los grupos mínimos conservan una suma con signo. -/
namespace CodexBCincoConCualquierDemoraFija
open Finset
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee)
open CodexBOchoFilas (U)
open CodexBGruposDeCodigo (Regla Densa Descifra cod grupo Menor minimo signo valor recupera)
open CodexBCuatroEntradasDeCadaBloque (capas)
open CodexBIgualdadEnElGrupoMenor (igualdad suma traslada)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b d m w n k : ℕ} {e : Regla b} {F : ℕ → Prop}
set_option maxHeartbeats 820000

noncomputable def marca (F : ℕ → Prop) (e : Regla b) (a d : ℕ) : ℕ → ℕ → ℤ
  | 0 => valor F e a d
  | k+1 => suma b (marca F e a d k)

theorem pierde (e : Regla b) (a d k : ℕ) {x y : ℕ} (h : x ≡ y [MOD (4^b)^(d-k)]) :
    marca F e a d k x=marca F e a d k y := by
  induction k generalizing x y with
  | zero =>
    rw [marca,valor,valor,show x%(4^b)^d=y%(4^b)^d from h]
  | succ k ih =>
    rw [marca,suma,suma]
    apply sum_congr rfl
    intro i _
    apply ih
    have t : (4^b)^(d-k)∣4^b*(4^b)^(d-(k+1)) := by
      rw [←pow_succ']
      exact pow_dvd_pow _ (by omega)
    exact ((h.mul_left' (4^b)).add_left _).of_dvd t

theorem alterna (hb : 0<b) (r : Descifra F e a d) (u : Menor F e a d m) (p : Sitio w)
    (g0 : (grupo F e a d w n).card=m) (k : ℕ) :
    (∑ s ∈ grupo F e a d w n, marca F e a d k s)=((-1:ℤ)^b)^k*m*signo w := by
  induction k generalizing w n with
  | zero =>
    have a : (∑ s ∈ grupo F e a d w n, marca F e a d 0 s)=∑ _s ∈ grupo F e a d w n, signo w :=
      sum_congr rfl (fun _ h=>by rw [marca];exact recupera hb r p h)
    rw [a,sum_const,g0,nsmul_eq_mul,pow_zero,one_mul]
  | succ k ih =>
    obtain ⟨z,v⟩ := capas p (b*n) b
    have l := (igualdad r u g0 v).2
    rw [marca,traslada r u g0 v]
    calc
      _ = ∑ i, ((-1:ℤ)^b)^k*m*signo (z i) :=
        sum_congr rfl (fun i _=>ih (v.sitios i) (l i))
      _ = _ := by
        rw [←Finset.mul_sum,v.cuenta,pow_succ]
        ring

theorem fija (hb : 0<b) (r : Descifra F e a d) (u : Menor F e a d m) (p : Sitio w)
    (g0 : (grupo F e a d w n).card=m) :
    (m:ℤ)*marca F e a d d 0=((-1:ℤ)^b)^d*m*signo w := by
  have t := alterna hb r u p g0 d
  have l : (∑ s ∈ grupo F e a d w n, marca F e a d d s)=∑ _s ∈ grupo F e a d w n, marca F e a d d 0 := by
    apply sum_congr rfl
    intro i _
    apply pierde
    rw [Nat.sub_self,pow_zero]
    exact Nat.modEq_one
  rw [l,sum_const,g0,nsmul_eq_mul] at t
  exact t

theorem imposible (c0 : Densa F) (hb : 0<b) (e : Regla b) (a d : ℕ) : ¬Descifra F e a d := by
  intro r
  obtain ⟨m,w,n,h,u,p,g⟩ := minimo c0 e a d
  obtain ⟨z,v⟩ := capas p (b*n) b
  have l := (igualdad r u g v).2
  have c : ((-1:ℤ)^b)^d*m≠0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by decide))) (by exact_mod_cast h.ne')
  have el (i) : signo (z i)=signo w := mul_left_cancel₀ c
    ((fija hb r u (v.sitios i) (l i)).symm.trans (fija hb r u p g))
  have t := v.cuenta
  simp_rw [el] at t
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  have k : signo w≠0 := by unfold signo;split <;> decide
  have y := congrArg (fun s : ℤ=>s^2) (mul_right_cancel₀ k t)
  change ((↑((4:ℕ)^b):ℤ)^2)=((-1:ℤ)^b)^2 at y
  rw [←pow_mul,mul_comm b 2,pow_mul,show (-1:ℤ)^2=1 by decide,one_pow] at y
  have q : (1:ℤ)<↑((4:ℕ)^b) := by exact_mod_cast (one_lt_pow₀ (by decide : 1<(4:ℕ)) hb.ne')
  nlinarith only [q,y]

theorem en_muestra (c : Densa F) (hb : 0<b) (e : Regla b) (a d : ℕ) :
    ∃ x y, Sitio x ∧ Sitio y ∧ F x ∧ F y ∧ cod e x d=cod e y d ∧
      ∃ i<b, lee (U^[i] (U^[a] x))≠lee (U^[i] (U^[a] y)) := by
  have t := imposible c hb e a d
  unfold Descifra at t
  push Not at t
  exact t

theorem indistinguibles (hb : 0<b) (e : Regla b) (a d : ℕ) :
    ∃ x y, Sitio x ∧ Sitio y ∧ cod e x d=cod e y d ∧
      ∃ i<b, lee (U^[i] (U^[a] x))≠lee (U^[i] (U^[a] y)) := by
  obtain ⟨x,y,p,q,_,_,t,h⟩ := en_muestra CodexBGruposDeCodigo.todos hb e a d
  exact ⟨x,y,p,q,t,h⟩

theorem una (e : ℕ → Fin 4) (d : ℕ) :
    ∃ x y, Sitio x ∧ Sitio y ∧ cod (b:=1) e x d=cod (b:=1) e y d ∧ lee x≠lee y := by
  obtain ⟨x,y,p,q,t,i,l,h⟩ := indistinguibles (b:=1) (by decide) e 0 d
  rw [show i=0 by omega] at h
  exact ⟨x,y,p,q,t,h⟩

end CodexBCincoConCualquierDemoraFija
#print axioms CodexBCincoConCualquierDemoraFija.pierde
#print axioms CodexBCincoConCualquierDemoraFija.alterna
#print axioms CodexBCincoConCualquierDemoraFija.fija
#print axioms CodexBCincoConCualquierDemoraFija.imposible
#print axioms CodexBCincoConCualquierDemoraFija.indistinguibles
#print axioms CodexBCincoConCualquierDemoraFija.en_muestra
#print axioms CodexBCincoConCualquierDemoraFija.una

