import CodexBComponentesYCoste

/- Codex B · Con fechas 0 a 44 y permiso local para 45 no hay
   término medio. O el número de componentes crece sublinealmente,
   o una progresión entera da componentes distintas. -/
namespace CodexBTransicionEnElNumeroDeGrupos
open Salidas (iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedConRelevos (Regla grupo)
open CodexBPermiso45
open CodexBPermisosLocales (localmente cilindro)
open CodexBMinimoDeDieciocho (exacta)
open CodexBMayorPorPunto (B mismo)
open CodexBComponentesYCoste (C caben exactas)
open Finset
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {P : Permiso} {L : Regla} {a b n N : ℕ}

def separa (L : Regla) (a b : ℕ) := 0<b ∧ (∀ i, viajero (a+b*i)) ∧
  ∀ i j, grupo L (a+b*i) (a+b*j) → i=j
def sublineal (L : Regla) := ∀ A, ∃ M, ∀ N≥M, A*C L N≤N
def lineal (L : Regla) := ∃ A M, ∀ N≥M, N<A*C L N

theorem entera (u : localmente P) (h : ¬exacta (regla P)) :
    ∃ a b, separa (regla P) a (B*b) := by
  have g := mt (basta (P:=P)) h
  unfold suficiente at g
  push Not at g
  obtain ⟨z,c,r⟩ := g
  obtain ⟨m,l,f⟩ := cilindro (P:=P) c
    (fun w p t=>u w p (fun e=>r ⟨w,p,e,t⟩))
  obtain ⟨w,p,e⟩ := representa c
  let v := 3^(2+peso 44 w)*m
  have d : 0<v := by unfold v;positivity
  have t (i : ℕ) : viajero (w+B*m*i) := by rw [mul_assoc,mismo];exact p
  have b (i : ℕ) : CodexBRedPorPrimerCorte.salida (paso P) (w+B*m*i) (z+v*i) := by
    have q : z+v*i ≡ z [MOD m] := by
      unfold v
      rw [mul_comm _ m,mul_assoc]
      exact Nat.add_mul_mod_self_left _ _ _
    apply termina (f _ q) (t i)
    rw [mul_assoc,B,(CodexBResiduoTrazo.avanza w 44 2 _).1,e]
    unfold v
    rw [mul_assoc]
  refine ⟨w,m,Nat.mul_pos (by decide) l,t,fun i j a=>?_⟩
  have s := (CodexBRedPorPrimerCorte.grupo (b i)).mp (conserva a)
  exact Nat.eq_of_mul_eq_mul_left d (Nat.add_left_cancel (CodexBRedPorPrimerCorte.unica s (b j)))

theorem cantidad (u : separa L a b) (l : a+b*n<N) : n+1≤C L N := by
  let s := (range (n+1)).image (fun i=>a+b*i)
  have q : #s=n+1 := by
    unfold s
    rw [card_image_of_injOn,card_range]
    intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left u.1 (Nat.add_left_cancel h)
  rw [←q]
  apply caben
  · intro x h
    obtain ⟨i,f,rfl⟩ := mem_image.mp h
    have t := Nat.mul_le_mul_left b (Nat.le_of_lt_succ (mem_range.mp f))
    exact ⟨u.2.1 i,by omega⟩
  intro x h y r g
  obtain ⟨i,f,rfl⟩ := mem_image.mp h
  obtain ⟨j,v,rfl⟩ := mem_image.mp r
  rw [u.2.2 i j g]

theorem inferior (u : separa L a b) (h : a<N) : N<(a+b+1)*C L N := by
  let k := N-1-a
  have e := Nat.mod_add_div k b
  have l := Nat.mod_lt k u.1
  have v : N ≤ a+b*(k/b+1) := by
    rw [Nat.mul_succ]
    unfold k at *
    omega
  have d : a+b*(k/b)<N := by unfold k at *;omega
  have q := cantidad u d
  have r := Nat.mul_le_mul_left (a+b+1) q
  have g : a+1≤(a+1)*(k/b+1) := by rw [Nat.mul_succ];omega
  rw [show a+b+1=a+1+b by omega,add_mul] at r
  rw [show a+b+1=a+1+b by omega]
  omega

theorem crece (u : localmente P) (h : ¬exacta (regla P)) : lineal (regla P) := by
  obtain ⟨x,y,r⟩ := entera u h
  exact ⟨_,x+1,fun _ l=>inferior r l⟩

theorem poco (h : exacta L) : sublineal L := by
  intro A
  let k := 13*A
  refine ⟨2^(26*k),fun N l=>?_⟩
  have d : 13*A≤2^k := Nat.lt_two_pow_self.le
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<13)
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _ d).trans (by rw [mul_comm];exact exactas h l)

theorem distinto (a : sublineal L) (b : lineal L) : False := by
  obtain ⟨k,n,h⟩ := b
  obtain ⟨m,g⟩ := a k
  exact (h (max n m) (le_max_left _ _)).not_ge (g _ (le_max_right _ _))

theorem equivalente (u : localmente P) :
    (sublineal (regla P) ↔ exacta (regla P)) ∧
    (lineal (regla P) ↔ ¬exacta (regla P)) :=
  ⟨⟨fun p=>of_not_not (fun h=>distinto p (crece u h)),poco⟩,
   ⟨fun a h=>distinto (poco h) a,crece u⟩⟩

end CodexBTransicionEnElNumeroDeGrupos
#print axioms CodexBTransicionEnElNumeroDeGrupos.entera
#print axioms CodexBTransicionEnElNumeroDeGrupos.inferior
#print axioms CodexBTransicionEnElNumeroDeGrupos.crece
#print axioms CodexBTransicionEnElNumeroDeGrupos.poco
#print axioms CodexBTransicionEnElNumeroDeGrupos.equivalente
