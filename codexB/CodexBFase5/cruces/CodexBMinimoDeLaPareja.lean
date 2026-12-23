import CodexBUnaSolaMitad

/- Codex B · Los cuatro únicos posibles orígenes menores de la
   primera V están por encima de la mitad o son esa mitad. La
   protección se extiende a todo positivo, sin exigir pertenencia a W. -/
namespace CodexBMinimoDeLaPareja
open Salidas (iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero continua)
open CodexBCuatroViajeros (origen Cuatro)
open CodexBUnicaEnLaCapa (fecha clasifica)
open CodexBDespuesDeLaV (cuatro recupera)
open CodexBImpulsoDelUltimo (racha)
open CodexBRectasConUnaV (padres Lista)
open CodexBUnaSolaMitad (Datos)
open CodexBRedDeOmar (Minima)
open CodexBCuatroEnlaces (ruta)
open CodexBCadenaDeRelevos (cadena)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x m R y i j L b v k : ℕ}
set_option maxHeartbeats 2400000

theorem cuatro_siempre (a : 7≤m) (u : 2^m∣x+1) (d : 4∣iterar m x)
    (e : x=origen b v) (q : y<x) (l : 2^L∣iterar (m+2) x+1)
    (A : i≤m+2+L) (f : iterar j y = iterar i x) (w : peso j y≤peso i x+b) :
    ∃ n t, i=m+2+t ∧ j=n+t ∧ Cuatro x m y n ∧ iterar n y = iterar (m+2) x := by
  have U := (cuatro u d).2
  rcases le_or_gt i (m+2) with h|h
  · have := fecha (by omega) u d e q h f w
    subst i
    rw [U] at w
    exact ⟨j,0,rfl,rfl,clasifica (by omega) u d e q f w,f⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h.le
  have g := dvd_trans (Nat.pow_dvd_pow 2 (by omega : t≤L)) l
  rw [Cota.sumaPeso,(racha g le_rfl).2,U] at w
  obtain ⟨n,N,E,B⟩ := recupera a u d e q g f w
  exact ⟨n,t,rfl,N,clasifica (by omega) u d e q E (by omega),E⟩

theorem lado (a : 7≤m) (u : 2^m∣x+1) (d : 4∣iterar m x)
    (e : x=origen b v) (q : y<x/2) (l : 2^L∣iterar (m+2) x+1)
    (A : i≤m+1+L) (f : iterar j y = iterar i (x/2)) :
    peso i (x/2)+b<peso j y := by
  by_contra! w
  have D := CodexBLongitudDelVector.punto u d (by omega)
  have F : peso (m+1) (x/2)=peso (m+2) x := by
    have := congrArg Prod.snd D.2
    simp only [Prod.snd_sub,CodexBCartografia.marca] at this
    omega
  have h : ∃ n, Cuatro x m y n := by
    rcases le_or_gt i (m+1) with r|r
    · obtain ⟨t,T⟩ := Nat.exists_eq_add_of_le r
      have g := continua f t
      rw [←T,←D.1] at g
      have h := (cuatro u d).2
      rw [T,Cota.sumaPeso] at F
      refine ⟨_,clasifica (by omega) u d e (by omega) g ?_⟩
      rw [Cota.sumaPeso,f]
      omega
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le r.le
    have g := f.trans (continua D.1 t).symm
    have v₁ : peso j y≤peso (m+2+t) x+b := by
      rw [Cota.sumaPeso,D.1,←F]
      rw [Cota.sumaPeso (m+1)] at w
      exact w
    obtain ⟨n,_,_,_,Z,_⟩ := cuatro_siempre a u d e (by omega) l (by omega) g v₁
    exact ⟨n,Z⟩
  obtain ⟨n,h⟩ := h
  unfold Cuatro at h
  have : 0<x := by omega
  omega

theorem demora (a : Datos x m R) (q : y<x/2) (A : i+1≤45*R)
    (f : iterar j y = iterar i (x/2)) : peso i (x/2)+45*R<peso j y := by
  obtain ⟨_,E⟩ := a.lista.origen15
  exact lado (by have := a.lista.largo;omega) a.lista.impares a.lista.pares E q
    a.racha (by omega) f

theorem radio (a : Datos x m R) (q : y<x/2) (h : k<R) :
    ¬cadena 45 k (x/2) y := by
  intro c
  obtain ⟨_,r⟩ := CodexBDistanciaConCoordenadas.registra c
  obtain ⟨i,f,j,t,g⟩ := CodexBCartografia.tope r
  have := demora a q (by omega : i+1≤45*R) g.1.symm
  have := Cota.tope j y
  omega

theorem ambas (a : Datos x m R) (h : 3≤R) : Minima x ∧ Minima (x/2) := by
  refine ⟨CodexBUnaSolaMitad.anterior a h,?_⟩
  by_contra f
  obtain ⟨y,z,i,j,q,r,s,u,v,_⟩ := CodexBNoventaYOcho.plazos f
  have := demora a q.2.1 (by omega : 14*i+1+1≤45*R) ((ruta s).2.trans (ruta r).2.symm)
  have := Cota.tope (14*j+1) y
  omega

end CodexBMinimoDeLaPareja
#print axioms CodexBMinimoDeLaPareja.cuatro_siempre
#print axioms CodexBMinimoDeLaPareja.lado
#print axioms CodexBMinimoDeLaPareja.demora
#print axioms CodexBMinimoDeLaPareja.radio
#print axioms CodexBMinimoDeLaPareja.ambas
