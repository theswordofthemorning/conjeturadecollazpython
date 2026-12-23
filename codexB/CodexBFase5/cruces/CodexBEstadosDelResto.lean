import CodexBFechaAlPesoMinimo

/- Codex B · Las posiciones impares libres se normalizan hasta dejar
   un uno en la parte ternaria. Sólo quedan q estados. -/
namespace CodexBEstadosDelResto
open CodexBSumasDeImpares (Forma Cubre desplaza prefija)
open CodexBDosOrdenesUnPeso (afin inyeccion tamano)
open Set
variable {k q r a b z x j : ℕ}
set_option maxHeartbeats 1350000

def seccion (k q r a : ℕ) := {t : ℕ | ∃ A, Forma r A ∧ A ≡ a [MOD 3^(k+1)] ∧ A%q=t}
def estados (k q r : ℕ) := seccion k q r 1

theorem acota (l : 0<q) : seccion k q r a⊆Iio q := by
  rintro _ ⟨A,_,_,rfl⟩
  exact Nat.mod_lt _ l

theorem finita (l : 0<q) : (seccion k q r a).Finite :=
  (Set.finite_Iio q).subset (acota l)

theorem gira (f : 2^j*a ≡ b [MOD 3^(k+1)]) (r q : ℕ) :
    afin q (2^j) 0 '' seccion k q r a ⊆ seccion k q r b := by
  rintro _ ⟨_,⟨A,u,h,rfl⟩,rfl⟩
  refine ⟨_,desplaza u j,((h.mul_left _).trans f),?_⟩
  unfold afin;rw [add_zero,Nat.mul_mod_mod]

theorem ordena (l : 0<q) (o : Nat.Coprime 2 q)
    (g : a%3≠0) (h : b%3≠0) (r k : ℕ) :
    (seccion k q r a).ncard≤(seccion k q r b).ncard := by
  obtain ⟨j,_,t⟩ := CodexBColocacionEnDieciocho.coloca h g k
  have v := Set.ncard_le_ncard (gira t r q) (finita l)
  rwa [(inyeccion (o.pow_left j) (acota l) 0).ncard_image] at v

theorem cuenta (l : 0<q) (o : Nat.Coprime 2 q) (g : a%3≠0) (r k : ℕ) :
    (seccion k q r a).ncard=(estados k q r).ncard :=
  le_antisymm (ordena l o g (by decide : 1%3≠0) r k)
    (ordena l o (by decide : 1%3≠0) g r k)

theorem criterio (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q) :
    Cubre r (3^(k+1)*q) ↔ estados k q r=Iio q := by
  constructor
  · intro g
    apply Set.Subset.antisymm (acota l)
    intro t p
    obtain ⟨x,h,m⟩ := Nat.chineseRemainder (c.pow_left (k+1)) 1 t
    have e := h.of_dvd (dvd_pow_self _ (by omega : k+1≠0))
    have u : x%3≠0 := by rw [Nat.ModEq] at e;omega
    obtain ⟨A,w,a⟩ := g x u
    obtain ⟨v,j⟩ := (Nat.modEq_and_modEq_iff_modEq_mul (c.pow_left _)).mpr a
    exact ⟨A,w,v.trans h,Eq.trans (j.trans m) (Nat.mod_eq_of_lt p)⟩
  intro e z m
  have r₁ := cuenta l o m r k
  rw [e,tamano] at r₁
  have v : seccion k q r z=Iio q := Set.eq_of_subset_of_ncard_le
    (acota l) (by rw [tamano,r₁]) (Set.finite_Iio q)
  have u : z%q∈seccion k q r z := by rw [v];exact Nat.mod_lt _ l
  obtain ⟨A,t,g,h⟩ := u
  exact ⟨A,t,(Nat.modEq_and_modEq_iff_modEq_mul (c.pow_left _)).mp ⟨g,h⟩⟩

theorem recobra (l : 0<q) (o : Nat.Coprime 2 q) (t : a%3≠0) (k r : ℕ)
    (j : ℕ) (e : 2^j ≡ a [MOD 3^(k+1)]) :
    afin q (2^j) 0 '' estados k q r=seccion k q r a := by
  apply Set.eq_of_subset_of_ncard_le (gira (a:=1) (by rwa [mul_one]) _ _) _ (finita l)
  rw [(inyeccion (o.pow_left j) (acota l) 0).ncard_image,cuenta l o t]
  exact le_rfl

end CodexBEstadosDelResto
#print axioms CodexBEstadosDelResto.acota
#print axioms CodexBEstadosDelResto.finita
#print axioms CodexBEstadosDelResto.gira
#print axioms CodexBEstadosDelResto.ordena
#print axioms CodexBEstadosDelResto.cuenta
#print axioms CodexBEstadosDelResto.criterio
#print axioms CodexBEstadosDelResto.recobra
