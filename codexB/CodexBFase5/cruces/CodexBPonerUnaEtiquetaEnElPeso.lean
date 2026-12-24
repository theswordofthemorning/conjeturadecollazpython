import CodexBEscalaDeLaBanda

/- Codex B · R294. Una fecha común N para todas las entradas y
   pesos K+t+8b. La carga se descodifica leyendo el peso y
   quitando los doses del valor alcanzado en N. -/
namespace CodexBPonerUnaEtiquetaEnElPeso
open Salidas (iterar)
open Reinicios (peso)
open CodexBImagenExacta (iguales imagen destinos)
open CodexBTriangulacionDeTodasLasRamas (uniforme)
open CodexBRepartoDirecto (entera)
open CodexBEscalaDeLaBanda (escala)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {M a m K N Y x y i t s b : ℕ}
set_option maxHeartbeats 2000000

def Cuadro (M K N m : ℕ) :=
  ∀ a<M, ∀ y, y%3≠0 → ∀ t<8, ∀ Y, 2^N*y≤Y →
    ∃ x s b, x%M=a ∧ peso N x=K+t+8*b ∧ iterar N x=2^s*y ∧
    3^(peso N x)*(Y+2^N)<2^N*iterar N x ∧
    (m+1)*(2^N*iterar N x)<(m+2)*(3^(peso N x)*(Y+2^N))

theorem completo (c : 0<M) (B : ℕ) :
    ∃ K N, ∀ j≤B, ∀ a<M, imagen a M N (K+j)=destinos := by
  obtain ⟨K,h⟩ := iguales c
  have t : ∃ n, ∀ N≥n, ∀ j<B+1, ∀ a<M, imagen a M N (K+j)=destinos := by
    apply uniforme
    exact fun j _=>h (K+j) (Nat.le_add_right ..)
  obtain ⟨n,u⟩ := t
  exact ⟨K,n,fun j l=>u n le_rfl j (by omega)⟩

theorem existe (c : 0<M) (m : ℕ) : ∃ K N, Cuadro M K N m := by
  obtain ⟨D,h⟩ := escala m
  obtain ⟨K,N,u⟩ := completo c (7+8*D)
  refine ⟨K,N,?_⟩
  intro a l y p t e Y r
  have g : 0<y := by omega
  have w : 2^N*y ≤ 3^(K+t)*(Y+2^N) :=
    r.trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨s,b,v,d,f⟩ := h _ _ (by positivity) w
  have o : 2^s*y∈imagen a M N (K+(t+8*b)) := by
    rw [u _ (by omega) a l]
    exact CodexBPasoTernario.unidad _ p _
  obtain ⟨x,_,i,j,q⟩ := o
  rw [←add_assoc] at j
  refine ⟨x,s,b,i,j,q,?_⟩
  have A : 3^peso N x*(Y+2^N)=3^(8*b)*(3^(K+t)*(Y+2^N)) := by
    rw [j,pow_add 3 (K+t)];ring
  have B : 2^N*iterar N x=2^s*(2^N*y) := by rw [q];ring
  rw [A,B]
  exact ⟨d,f⟩

theorem dentro (pY : 0<Y) (u : m*(m+2)*2^N≤Y)
    (v : 3^(peso N x)*(Y+2^N)<2^N*iterar N x)
    (f : (m+1)*(2^N*iterar N x)<(m+2)*(3^(peso N x)*(Y+2^N))) :
    Y<x ∧ m*x<(m+1)*Y := by
  constructor
  · have r := RelojPar.altos N x
    have p : 2^N*iterar N x≤2^N*(iterar N x+1) := Nat.mul_le_mul_left _ (by omega)
    have l := Nat.lt_of_mul_lt_mul_left (v.trans_le (p.trans r))
    have k : 2^(N-peso N x)≤2^N := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have b : 3^peso N x*x≤2^N*iterar N x := by rw [entera];omega
  have e : (m+1)*x<(m+2)*(Y+2^N) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^peso N x)
    rw [mul_left_comm,mul_left_comm (3^peso N x) (m+2)]
    exact (Nat.mul_le_mul_left (m+1) b).trans_lt f
  by_cases z : m=0
  · subst m;simpa using pY
  have o := Nat.mul_lt_mul_of_pos_left e (Nat.pos_of_ne_zero z)
  apply Nat.lt_of_mul_lt_mul_left (a:=m+1)
  nlinarith only [u,o]

end CodexBPonerUnaEtiquetaEnElPeso
#print axioms CodexBPonerUnaEtiquetaEnElPeso.completo
#print axioms CodexBPonerUnaEtiquetaEnElPeso.existe
#print axioms CodexBPonerUnaEtiquetaEnElPeso.dentro

