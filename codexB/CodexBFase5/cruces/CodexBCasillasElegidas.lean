import CodexBTamanoDeLaRampa
import CodexBRelojSinCota

/- Codex B · Dos casillas elegidas de antemano. El encuentro
   puede ser tardío y el compañero tan próximo como se pida. -/
namespace CodexBCasillasElegidas
open Salidas (T iterar)
open Reinicios (peso)
open CodexBResiduoTrazo (modulo avanza tamano)
open CodexBUltimoBrazo (V)
open CodexBGiroDeDosCasillas (altura razon)
open CodexBBandaDeDosCasillas (dentro compara uniforme)
open CodexBRectanguloDeDosCasillas (prepara)
open CodexBProlongaLaAltura (altas rampa cita hereda)
open CodexBPrecioDeLaRampa (grande temprano altura_uno)
open CodexBTamanoDeLaRampa (umbral)
open CodexBCincoDescartes (descarta Descarta)
open CodexBRelojSinCota (vista)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r j h s k c a b y x A : ℕ} {L U : ℝ}
set_option maxHeartbeats 2100000

structure Cruce (L U : ℝ) (j a b y x : ℕ) : Prop where
  sube : rampa j a b y x
  vertice : iterar (j+a+b) y=V x
  peso_total : peso (j+a+b) y=peso j y+a
  encuentro : iterar (j+a+b+1) y=T x
  inferior : L*y < (x:ℝ)
  superior : (x:ℝ)<U*y
  pendiente : altas (j+a+b+1) y
  encima : ∀ i, 0 < i → i≤j+a+b+1 → y < iterar i y
  visita : vista y (j+a+b+1)
  tacha : Descarta y x

def enlace (r j h s k c a b : ℕ) (F : ℕ → ℕ → Prop) :=
  ∃ u<2^(k+a+b), ∃ v<3^(a-(c+1)+(h+peso j r)), ∀ n,
    F (r+modulo j h*(u+2^(k+a+b)*n))
      (s+modulo k c*(v+3^(a-(c+1)+(h+peso j r))*n))

theorem entrega (p : 2/3≤L) (d : L<U) (u : U≤1)
    (g : altas j y) (f : rampa j a b y x) (o : x%2=1) (t : grande j y L U)
    (v : dentro L U (razon j (peso j y) a b)) : Cruce L U j a b y x := by
  obtain ⟨i,m,l,r,z⟩ := temprano p d u g f o t v
  obtain ⟨e,w,q⟩ := cita f o
  have c : iterar (j+a+b+1) y = iterar 1 x := by rw [q,iterar,iterar]
  exact ⟨f,e,w,q,i,m,r,z,⟨x,by omega,l,1,c.symm⟩,
    descarta (by omega) l ((CodexBIdentidad.shortcut _ _).mpr ⟨_,1,c⟩)⟩

theorem enlaza {F : ℕ → ℕ → Prop} (m : r<modulo j h) (g : altas j r)
    (l : s<modulo k c) (i : 0<k) (o : s%2=1)
    (t : c+1≤a) (v : 3^(c+1)∣2^b*V s+1)
    (p : ∀ y x, altas j y → peso j y=peso j r → x%2=1 → rampa j a b y x → F y x) :
    enlace r j h s k c a b F := by
  have t1 : iterar j r < 3^(h+peso j r) := by
    rw [add_comm,pow_add]
    exact tamano m
  have t2 : V s<2^k*3^(c+1) := by
    unfold modulo at l
    rw [V,pow_succ 3,←mul_assoc]
    omega
  obtain ⟨q,q1,z,z1,S⟩ := prepara t t1 t2 v
  refine ⟨q,q1,z,z1,fun n=>p _ _ (hereda g _ _) (avanza _ _ _ _).2 ?_ ?_⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.ne'
    rw [modulo,pow_succ',mul_assoc 2,mul_assoc 2,Nat.add_mul_mod_self_left]
    exact o
  rw [rampa,(avanza _ _ _ _).1]
  have M (w : ℕ) : V (s+modulo k c*w)=V s+2^k*3^(c+1)*w := by
    rw [V,V,modulo,pow_succ 3];ring
  rw [M]
  exact S n

theorem todas (m : r<modulo j h) (g : altas j r)
    (l : s<modulo k c) (i : 0<k) (o : s%2=1) (A : ℕ)
    (p : 2/3≤L) (d : L<U) (u : U≤1) :
    ∃ a b, A≤a ∧ c+1≤a ∧ enlace r j h s k c a b (Cruce L U j a b) := by
  obtain ⟨n,v⟩ := umbral d
  obtain ⟨a,b,t,w,S⟩ := compara d (altura j (peso j r)) (by unfold altura;positivity)
    (by linarith) c s (A+c+1+j+j+n)
  refine ⟨a,b,by omega,by omega,enlaza m g l i o (by omega) w ?_⟩
  intro y x G e O f
  apply entrega p d u G f O (v (by omega) f)
  rw [e]
  exact S

theorem acotada (l : s<modulo k c) (i : 0<k) (o : s%2=1) (A : ℕ)
    (p : 2/3≤L) (d : L<U) (u : U≤1) (C : ℝ) :
    ∃ B, ∀ j w : ℕ, 1≤altura j w → altura j w≤C →
      ∃ a b, A≤a ∧ c+1≤a ∧ a+b≤B ∧ ∀ r h, r<modulo j h → altas j r → peso j r=w →
        enlace r j h s k c a b (fun y x => rampa j a b y x ∧
            (grande j y L U → Cruce L U j a b y x)) := by
  obtain ⟨B,f⟩ := uniforme c s (A+c+1) (L:=L) (by linarith) d C
  refine ⟨B,fun j w a t=>?_⟩
  obtain ⟨a,b,M,b1,v,q⟩ := f _ a t
  refine ⟨a,b,by omega,by omega,b1,fun r h m g e=>enlaza m g l i o (by omega) v ?_⟩
  intro y x G E O z
  refine ⟨z,fun t=>entrega p d u G z O t ?_⟩
  rw [E,e]
  exact q

end CodexBCasillasElegidas
#print axioms CodexBCasillasElegidas.entrega
#print axioms CodexBCasillasElegidas.enlaza
#print axioms CodexBCasillasElegidas.todas
#print axioms CodexBCasillasElegidas.acotada
