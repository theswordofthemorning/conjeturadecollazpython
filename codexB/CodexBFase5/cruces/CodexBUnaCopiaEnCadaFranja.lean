import CodexBPonerUnaEtiquetaEnElPeso

/- Codex B · R295. Todo el intervalo 1..floor(Y/C) se inserta
   sin multiplicidad en CADA resto de un módulo fijado, en
   Y<x<(1+1/m)Y. La aplicación conserva la clase identitaria.
   La descodificación no necesita Y ni el residuo de partida. -/
namespace CodexBUnaCopiaEnCadaFranja
open Salidas (iterar)
open Reinicios (peso)
open CodexBOchoEtiquetasEnLaBanda (Guarda guarda conserva sin_perdida)
open CodexBPonerUnaEtiquetaEnElPeso (Cuadro existe dentro)
open CodexBUnidadConEtiqueta (misma)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {K N m M a x y z t C Y : ℕ}
set_option maxHeartbeats 1600000

def Codigo (K N x z : ℕ) := ∃ t u i b, Guarda x u t ∧ t<8 ∧
  peso N z=K+t+8*b ∧ iterar N z=2^i*u

def Cabe (C Y x : ℕ) := 0<x ∧ C*x≤Y
def Franja (M a m Y z : ℕ) := z%M=a ∧ Y<z ∧ m*z<(m+1)*Y
def factor (N m : ℕ) := (27+m*(m+2))*2^N

theorem decodifica (p : Codigo K N x z) (q : Codigo K N y z) : x=y := by
  obtain ⟨s,u,i,b,g,h,k,r⟩ := p
  obtain ⟨t,v,j,c,f,l,m,w⟩ := q
  rw [show t=s by omega] at f
  exact sin_perdida g f (r.symm.trans w)

theorem clase (p : Codigo K N x z) : Identicos x z := by
  obtain ⟨t,u,i,b,g,_,_,e⟩ := p
  have q := QuinceMenos.adelante N z
  rw [e] at q
  exact identicos_trans (conserva g) (identicos_symm (identicos_trans q (misma u i)))

theorem conserva_pares (p : Codigo K N x z) (q : Codigo K N y t) :
    Identicos z t ↔ Identicos x y :=
  ⟨fun h=>identicos_trans (clase p) (identicos_trans h (identicos_symm (clase q))),
    fun h=>identicos_trans (identicos_symm (clase p)) (identicos_trans h (clase q))⟩

theorem punto (h : Cuadro M K N m) (l : a<M) (g : Cabe (factor N m) Y x) :
    ∃ z, Franja M a m Y z ∧ Codigo K N x z := by
  obtain ⟨p,f⟩ := g
  obtain ⟨u,t,v,r,e⟩ := guarda p
  have w : 0<factor N m := by unfold factor;positivity
  have s : 0<Y := (Nat.mul_pos w p).trans_le f
  have b : m*(m+2)*2^N≤Y :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left (m*(m+2)) 27)).trans
      ((Nat.le_mul_of_pos_right _ p).trans f)
  have j : 2^N*u≤Y := calc
    _ ≤ 2^N*(27*x) := Nat.mul_le_mul_left _ e
    _ = (27*2^N)*x := by ring
    _ ≤ _ := (Nat.mul_le_mul_right x (Nat.mul_le_mul_right _ (Nat.le_add_right 27 _))).trans f
  obtain ⟨z,i,c,k,o,y,d,D⟩ := h _ l _ v.1.2 _ r _ j
  exact ⟨z,⟨k,dentro s b d D⟩,t,u,i,c,v,r,o,y⟩

theorem simultanea (p : 0<M) (m : ℕ) :
    ∃ C K N, 0<C ∧ ∀ a<M, ∀ Y, ∃ f : ℕ → ℕ,
      Set.InjOn f {x | Cabe C Y x} ∧
      ∀ x, Cabe C Y x → Franja M a m Y (f x) ∧ Codigo K N x (f x) := by
  classical
  obtain ⟨K,N,h⟩ := existe p m
  refine ⟨factor N m,K,N,by unfold factor;positivity,?_⟩
  intro a l Y
  have r (x : ℕ) : ∃ z, Cabe (factor N m) Y x → Franja M a m Y z ∧ Codigo K N x z := by
    by_cases g : Cabe (factor N m) Y x
    · obtain ⟨z,v⟩ := punto h l g
      exact ⟨z,fun _=>v⟩
    exact ⟨0,fun b=>False.elim (g b)⟩
  choose f t using r
  refine ⟨f,?_,t⟩
  intro x u y v e
  have q := (t x u).2
  rw [e] at q
  exact decodifica q (t y v).2

end CodexBUnaCopiaEnCadaFranja
#print axioms CodexBUnaCopiaEnCadaFranja.decodifica
#print axioms CodexBUnaCopiaEnCadaFranja.clase
#print axioms CodexBUnaCopiaEnCadaFranja.conserva_pares
#print axioms CodexBUnaCopiaEnCadaFranja.punto
#print axioms CodexBUnaCopiaEnCadaFranja.simultanea

