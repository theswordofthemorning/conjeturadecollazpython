import CodexBOrdenDeLaBola

/- Codex B · Si el orden es compatible, a cada sitio se le puede
   asignar un desplazamiento entero. Todas las rutas visibles a un
   mismo sitio dan exactamente el mismo desplazamiento. -/
namespace CodexBEscalaDeLaBola
open Real
open CodexBCartografia (Coordenadas Ruta marca anota enlace ventana tope)
open CodexBBolaDeLaCarta (Bola)
open CodexBComparacionDeRutas (valor formula suma)
open CodexBRedEnUno (radio)
open CodexBOrdenDelMapa (paso)
open CodexBOrdenDeLaBola (Compatible Hilo Lectura dentro)
open CodexBTrasladaCita (factor)
open Salidas (iterar)
open Reinicios (peso)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x a b y n R i j D : ℕ} {u v : Coordenadas} {d : ℕ → ℕ}
set_option maxHeartbeats 360000

structure Escala (R x : ℕ) (d : ℕ → ℕ) : Prop where
  pos : ∀ y, 0<d y
  divide : ∀ y, 6^45∣d y
  lee : ∀ ⦃y u⦄, Lectura R x y u → log (d y)=log ((6:ℝ)^radio R)+valor u
  orden : ∀ ⦃a b⦄, Bola R x a → Bola R x b → a≤b → d a≤d b

theorem log_le (p : 0<a) (q : 0<b) (f : log a≤log b) : a≤b := by
  exact_mod_cast (log_le_log_iff (by positivity : (0:ℝ)<a) (by positivity : (0:ℝ)<b)).mp f

theorem log_eq (p : 0<a) (q : 0<b) (f : log a=log b) : a=b :=
  le_antisymm (log_le p q f.le) (log_le q p f.ge)

theorem reservada (p : i+45≤D) (q : j+45≤D) (x y : ℕ) :
    6^45∣paso D x i j y := by
  have t := Cota.tope j y
  rw [show (6:ℕ)=2*3 by decide,mul_pow,paso,factor]
  apply dvd_mul_of_dvd_right
  rw [mul_comm (3^_)]
  exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega))

theorem cifra (p : Hilo R x y u) :
    ∃ g : ℕ, 0<g ∧ 6^45∣g ∧ log g=log ((6:ℝ)^radio R)+valor u := by
  obtain ⟨n,l,r⟩ := p
  obtain ⟨j,f,i,s,m⟩ := tope r
  have t : i+45≤radio R := by unfold radio;omega
  have w : j+45≤radio R := by unfold radio;omega
  exact ⟨paso (radio R) x i j y,by unfold paso factor;positivity,reservada t w x y,
    formula m (by omega) (by omega)⟩

theorem sitio (p : Compatible R x) (y : ℕ) :
    ∃ g : ℕ, 0<g ∧ 6^45∣g ∧ ∀ u, Lectura R x y u →
      log g=log ((6:ℝ)^radio R)+valor u := by
  by_cases l : Bola R x y
  · obtain ⟨n,f,u,r⟩ := l
    have t : Hilo R x y u := ⟨n,f,r⟩
    obtain ⟨g,e,a,b⟩ := cifra t
    exact ⟨g,e,a,fun v h=>by
      rw [b,le_antisymm (p (.inl t) h le_rfl) (p h (.inl t) le_rfl)]⟩
  exact ⟨6^45,by positivity,dvd_refl _,fun _ h=>(l (CodexBOrdenDeLaBola.cabe h)).elim⟩

theorem existe (p : Compatible R x) : ∃ d, Escala R x d := by
  obtain ⟨d,k⟩ := Classical.axiomOfChoice (sitio p)
  have e := fun y=>(k y).1
  have f := fun y=>(k y).2.1
  have h := fun y=>(k y).2.2
  refine ⟨d,e,f,fun y u=>h y u,?_⟩
  rintro a b ⟨n,l,u,t⟩ ⟨m,k,v,r⟩ q
  have U : Lectura R x a u := .inl ⟨n,l,t⟩
  have V : Lectura R x b v := .inl ⟨m,k,r⟩
  apply log_le (e _) (e _)
  rw [h _ _ U,h _ _ V]
  exact add_le_add_right (p U V q) _

theorem centro (s : Escala R x d) : d x=6^radio R := by
  have t : Lectura R x x 0 := .inl ⟨0,Nat.zero_le _,.cero _⟩
  refine log_eq (a:=d x) (b:=6^(radio R)) (s.pos x) (Nat.pow_pos (by decide : 0<6)) ?_
  have z : valor 0=(0:ℝ) := by simp only [valor,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,zero_mul,sub_zero]
  rw [s.lee t,z,add_zero,Nat.cast_pow,Nat.cast_ofNat]

theorem vecino (s : Escala R x d) (p : Bola R x a) (q : Bola R x b)
    (e : anota b j a i u) (t : i≤45) (f : j≤45)
    (h : CodexBEncuentroDieciseis.viajero a) (l : CodexBEncuentroDieciseis.viajero b)
    (w : d a=6^45*n) : d b=paso 45 a i j b*n := by
  obtain ⟨k,g,v,r⟩ := p
  have A : Lectura R x a v := .inl ⟨k,g,r⟩
  have B : Lectura R x b (u+v) := .inr ⟨q,a,u,v,⟨l,h,j,i,f,t,e⟩,⟨k,g,r⟩,rfl⟩
  have N : 0<n := Nat.pos_of_ne_zero (fun z=>by have := s.pos a;rw [w,z,mul_zero] at this;omega)
  have L : 0<paso 45 a i j b := by unfold paso factor;positivity
  have c := s.lee A
  rw [w,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,Nat.cast_ofNat] at c
  refine log_eq (s.pos b) (Nat.mul_pos L N) ?_
  rw [s.lee B,suma,Nat.cast_mul,log_mul (by positivity) (by positivity),formula e t f]
  linarith only [c]

end CodexBEscalaDeLaBola
#print axioms CodexBEscalaDeLaBola.reservada
#print axioms CodexBEscalaDeLaBola.existe
#print axioms CodexBEscalaDeLaBola.centro
#print axioms CodexBEscalaDeLaBola.vecino
