import CodexBEntradaAislada
/- Codex B · Objetivos concretos a 19 y 20 tritos. Para cada
   posible corte basta una lista de desvíos y un arco que
   contenga la posición prescrita. -/
namespace CodexBDesviosPorPadre
open Salidas (iterar T)
open Reinicios (peso)
open CodexBArranque (P Padre)
open CodexBEntradaAislada (alcanza valido entrega)
open CodexBAisladoDeLasUves (despejado)
open CodexBArco (eleva correcto)
open CodexBVentanaTernaria (largo recorta)
open CodexBVerificaRodeo (Fila rodeo fila posicion_fila lee)
open CodexBTablaDeRodeos (tabla correcta)
open CodexBRodeoDeLosCortes (dobla evita libre obstaculo prepara)
open CodexBPresupuestoDeRodeo (Via)
open CodexBColocacionEnDieciocho (coloca)
open CodexBPasoTernario (unidad)

structure Meta where
  r : ℕ
  t : ℕ
  h : ℕ
  a : ℕ
structure Opcion where
  k : ℕ
  b : ℕ
  n : ℕ
abbrev Plan := List (ℕ × List Opcion)

def apta (g : Meta) :=
  decide (g.t<9 ∧ g.h≤19 ∧ 4+peso 16 g.r=g.h+1) &&
  despejado 243 (P g.r g.t) &&
  eleva (3^(g.h+1)) 8 2 (12+g.a) == iterar 16 (P g.r g.t)%(3^(g.h+1))
def indice (g : Meta) (v : Opcion) :=
  let m := largo g.h
  (g.a%m+m-v.b%m)%m
def buena (f : Fila) (v : Opcion) := decide (v.k≤266) && rodeo tabla f v.k v.b v.n
def prueba (lista : List Meta) (v : List Opcion) (f : Fila) :=
  v.all (buena f) && lista.all (fun g=>v.any (fun t=>decide (indice g t≤t.n)))
def cubre (lista : List Meta) (plan : Plan) (f : Fila) :=
  plan.any (fun a=>a.1==f.r && prueba lista a.2 f)
def atestigua (lista : List Meta) (r : ℕ) :=
  decide (peso 16 r≤14) || lista.any (fun g=>g.r==r)
def datos (lista : List Meta) (plan : Plan) :=
  lista.all apta=true ∧ tabla.all (cubre lista plan)=true ∧ QuinceMenos.pendientes.all (atestigua lista)=true

attribute [local irreducible] T iterar peso QuinceMenos.pendientes tabla
variable {x y z n i : ℕ} {g : Meta} {v : Opcion} {lista : List Meta} {plan : Plan} {f : Fila}

theorem sale (h : datos lista plan) (p : g∈lista) (r : f∈tabla) :
    ∃ v, v.k≤266 ∧ rodeo tabla f v.k v.b v.n=true ∧ indice g v≤v.n := by
  have c := List.all_eq_true.mp h.2.1 _ r
  rw [cubre,List.any_eq_true] at c
  obtain ⟨a,_,t⟩ := c
  rw [Bool.and_eq_true,prueba,Bool.and_eq_true] at t
  obtain ⟨v,l,m⟩ := List.any_eq_true.mp (List.all_eq_true.mp t.2.2 _ p)
  have b := List.all_eq_true.mp t.2.1 _ l
  rw [buena,Bool.and_eq_true,decide_eq_true_eq] at b
  exact ⟨v,b.1,b.2,of_decide_eq_true m⟩

theorem posicion (g : Meta) (v : Opcion) :
    2^(indice g v)*2^v.b ≡ 2^g.a [MOD 3^(g.h+1)] := by
  let m := largo g.h
  have t : 0<m := by unfold m largo;positivity
  have h : v.b%m≤g.a%m+m := by have := Nat.mod_lt v.b t;omega
  have e : (indice g v+v.b)%m=g.a%m := by
    change (((g.a%m+m-v.b%m)%m)+v.b)%m=g.a%m
    rw [Nat.mod_add_mod,←Nat.add_mod_mod,Nat.sub_add_cancel h,Nat.add_mod_right,Nat.mod_mod]
  rw [←pow_add]
  apply (recorta _ g.h).symm.trans
  rw [show (indice g v+v.b)%largo g.h=g.a%largo g.h from e]
  exact recorta _ _

theorem camino (h : datos lista plan) (p : g∈lista) (b : g.h≤19) (q : z%3≠0) :
    ∃ v, v ≡ 2^g.a [MOD 3^(g.h+1)] ∧ Via v z 4649046134 2 := by
  have t : largo g.h≤2324522934 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<3) b)
  obtain ⟨w,r,_,u,s⟩ := prepara q (by decide : 266≤7874256)
  by_cases m : libre w (largo g.h)
  · have j : 2^g.a%3≠0 := by simpa only [mul_one] using unidad 1 (by decide) g.a
    obtain ⟨i,e,c⟩ := coloca j r g.h
    exact ⟨_,c,((dobla r m e).une u).amplia (by omega) (by decide)⟩
  obtain ⟨d,l,k,i,j⟩ := obstaculo m
  have a : 266<d := lt_of_not_ge (fun h=>s d l h j)
  obtain ⟨f,t0,e⟩ := lee correcta j
  obtain ⟨v,b0,v0,o⟩ := sale h p t0
  obtain ⟨y,py,_,pa,pb,pc⟩ := evita r i e t0 (b0.trans_lt a) v0
  have x := (posicion_fila (fila correcta t0).1).1
  have b1 := pb.of_dvd (pow_dvd_pow 3 (show g.h+1≤f.h-1 by omega))
  have v1 : indice g v<largo g.h := Nat.mod_lt _ (by unfold largo;positivity)
  exact ⟨_,((b1.mul_left _).trans (posicion g v)),
    (((dobla py pc o).une pa).une u).amplia (by omega) le_rfl⟩

theorem aplica (h : datos lista plan) (p : g∈lista) (e : Padre g.r) :
    valido g.r g.t ∧ alcanza g.r g.t 4649046134 := by
  have a := List.all_eq_true.mp h.1 _ p
  rw [apta,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,correcto] at a
  refine ⟨⟨a.1.1.1,a.1.2⟩,entrega e a.1.1.1 ?_⟩
  intro z q
  obtain ⟨v,c,d⟩ := camino h p a.1.1.2.1 q
  refine ⟨v,?_,d⟩
  rw [a.1.1.2.2]
  exact (c.mul_left _).trans (by rw [←pow_add];exact a.2)

end CodexBDesviosPorPadre
#print axioms CodexBDesviosPorPadre.sale
#print axioms CodexBDesviosPorPadre.posicion
#print axioms CodexBDesviosPorPadre.camino
#print axioms CodexBDesviosPorPadre.aplica
