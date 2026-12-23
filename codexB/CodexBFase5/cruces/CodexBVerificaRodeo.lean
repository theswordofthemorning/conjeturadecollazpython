import CodexBPreimagenesConRelevo
import CodexBCicloTernario

/- Codex B · Certifica el número de duplicaciones disponibles
   después de tomar la preimagen impar en una posición elegida.
   Los exponentes de las potencias se comprueban por reducción. -/
namespace CodexBVerificaRodeo
open CodexBArco (eleva correcto)
open CodexBVentanaTernaria (largo recorta)
open CodexBCicloTernario (posicion)
open CodexBClasesCriticas (clases pertenece)

structure Fila where
  r : ℕ
  h : ℕ
  a : ℕ
  b : ℕ
  k : ℕ
  c : ℕ

def periodo (h l : ℕ) := largo (min (h-1) l - 1)
def distancia (h c : ℕ) (g : Fila) :=
  let m := periodo h g.h
  (g.a%m+m-c%m)%m
def entrada (f : Fila) := decide (21≤f.h ∧ f.r<3^f.h) &&
  eleva (3^f.h) 8 2 f.a == f.r
def rodeo (filas : List Fila) (f : Fila) (k c n : ℕ) :=
  let m := 3^f.h
  (eleva m 8 2 k*(3*eleva m 8 2 c+1))%m == f.r &&
    filas.all (fun g=>decide (n<distancia f.h c g))
def verifica (filas : List Fila) (f : Fila) :=
  entrada f && decide (f.k≤266) &&
  rodeo filas f 0 f.b 7874256 && rodeo filas f f.k f.c 258280326
def datos (filas : List Fila) := filas.map (fun f=>(f.r,f.h))=clases ∧ filas.all (verifica filas)=true

variable {filas : List Fila} {f g : Fila} {x y d k n m a b c i : ℕ}

theorem lee (h : datos filas) (p : pertenece x) :
    ∃ f∈filas, x ≡ f.r [MOD 3^f.h] := by
  obtain ⟨z,u,e⟩ := p
  rw [←h.1] at u
  obtain ⟨f,v,rfl⟩ := List.mem_map.mp u
  exact ⟨f,v,e.trans (Nat.mod_eq_of_lt (e ▸ Nat.mod_lt _ (by positivity))).symm⟩

theorem fila (h : datos filas) (p : f∈filas) :
    entrada f=true ∧ f.k≤266 ∧ rodeo filas f 0 f.b 7874256=true ∧
      rodeo filas f f.k f.c 258280326=true := by
  have u := List.all_eq_true.mp h.2 _ p
  simpa only [verifica,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using u

theorem posicion_fila (p : entrada f=true) : 21≤f.h ∧ 2^f.a ≡ f.r [MOD 3^f.h] := by
  rw [entrada,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,correcto] at p
  exact ⟨p.1.1,p.2.trans (Nat.mod_eq_of_lt p.1.2).symm⟩

theorem posicion_salida (p : rodeo filas f k b n=true) :
    2^k*(3*2^b+1) ≡ f.r [MOD 3^f.h] := by
  simp only [rodeo,Bool.and_eq_true,beq_iff_eq,correcto] at p
  let M := 3^f.h
  have v (i : ℕ) : 2^i ≡ 2^i%M [MOD M] := (Nat.mod_mod _ _).symm
  have g := (v k).mul (((v b).mul_left 3).add_right 1)
  have u : f.r<M := p.1 ▸ Nat.mod_lt _ (by positivity)
  exact g.trans (p.1.trans (Nat.mod_eq_of_lt u).symm)

theorem diferencia (h : 2^a ≡ 2^(b+i) [MOD 3^(d+1)]) :
    (a%largo d+largo d-b%largo d)%largo d= i%largo d := by
  let m := largo d
  have t : 0<m := by unfold m largo;positivity
  have g : a%m = (b+i)%m := posicion ((recorta a d).trans h) (Nat.mod_lt _ t)
  have l : a%m+m ≥ b%m := by have := Nat.mod_lt b t;omega
  change _ ≡ i [MOD m]
  apply Nat.ModEq.add_right_cancel' (b%m)
  rw [Nat.sub_add_cancel l,g]
  exact (Nat.add_mod_right _ _).trans ((Nat.mod_mod _ _).trans (by rw [add_comm,Nat.add_mod_mod]))

theorem espacio (h : datos filas) (p : f∈filas) (v : rodeo filas f k b n=true)
    (u : y ≡ 2^b [MOD 3^(f.h-1)]) (t : i≤n) : ¬pertenece (2^i*y) := by
  intro a
  obtain ⟨g,w,e⟩ := lee h a
  have l := (posicion_fila (fila h p).1).1
  obtain ⟨s,c⟩ := posicion_fila (fila h w).1
  let d := min (f.h-1) g.h - 1
  have j : d+1≤f.h-1 := by unfold d;omega
  have r : d+1≤g.h := by unfold d;omega
  have b1 : 2^g.a ≡ 2^(b+i) [MOD 3^(d+1)] := by
    rw [add_comm b i,pow_add 2]
    exact ((c.trans e.symm).of_dvd (pow_dvd_pow 3 r)).trans
      ((u.of_dvd (pow_dvd_pow 3 j)).mul_left _)
  have b2 : distancia f.h b g= i%largo d := diferencia b1
  simp only [rodeo,Bool.and_eq_true] at v
  have q := of_decide_eq_true (List.all_eq_true.mp v.2 _ w)
  exact q.not_ge (b2.le.trans ((Nat.mod_le i _).trans t))

end CodexBVerificaRodeo
#print axioms CodexBVerificaRodeo.lee
#print axioms CodexBVerificaRodeo.posicion_salida
#print axioms CodexBVerificaRodeo.espacio
