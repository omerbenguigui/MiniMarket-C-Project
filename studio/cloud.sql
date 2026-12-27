create table public.studio_vault (
 owner_id uuid not null default auth.uid() references auth.users(id) on delete cascade,
 slot smallint not null check(slot between 1 and 20),
 version bigint not null default 1 check(version > 0),
 payload text not null check(octet_length(payload) between 60 and 2500000),
 primary key(owner_id,slot)
);
alter table public.studio_vault enable row level security;
revoke all on public.studio_vault from public,anon,authenticated;
grant select,insert(slot,payload),update(version,payload),delete on public.studio_vault to authenticated;
create policy personal_snapshots on public.studio_vault for all to authenticated
using ((select auth.uid())=owner_id) with check ((select auth.uid())=owner_id);
